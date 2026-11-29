use anyhow::{Context, Result, anyhow, ensure};
use metal::{
    Buffer, CommandBuffer, CommandQueue, CompileOptions, ComputePipelineState, Device,
    MTLCommandBufferStatus, MTLResourceOptions, MTLSize,
};
use objc::rc::autoreleasepool;
use rayon::prelude::*;
use std::{ffi::c_void, mem::size_of_val, ops::Range, slice};

use crate::descent::{OrbitResults, PREIMAGE_MASK, Window, descends, push_pending};

const LANES_PER_DISPATCH: u64 = 1 << 20;

pub struct Gpu {
    device: Device,
    queue: CommandQueue,
    pipeline: ComputePipelineState,
    group_size: u64,
}

struct ResultBuffer {
    flags: Buffer,
    dispatch: Option<(CommandBuffer, Range<u64>)>,
}

impl ResultBuffer {
    fn new(flags: Buffer) -> Self {
        Self {
            flags,
            dispatch: None,
        }
    }

    fn results(&mut self) -> Result<(u64, &[u8])> {
        let (command, slots) = self.dispatch.take().context("no Metal command submitted")?;
        command.wait_until_completed();
        let status = command.status();
        ensure!(
            status == MTLCommandBufferStatus::Completed,
            "Metal command did not complete: {status:?}"
        );
        let len = (slots.end - slots.start) as usize;
        // This buffer is initialized during submission and the GPU has finished writing it.
        let results = unsafe { slice::from_raw_parts(self.flags.contents().cast::<u8>(), len) };
        Ok((slots.start, results))
    }
}

impl Drop for ResultBuffer {
    fn drop(&mut self) {
        // Drain any queued command if processing the other buffer returned an error.
        if let Some((command, _)) = &self.dispatch {
            command.wait_until_completed();
        }
    }
}

impl Gpu {
    pub fn new() -> Result<Self> {
        autoreleasepool(|| {
            let device = Device::system_default().ok_or_else(|| anyhow!("no Metal device"))?;
            let options = CompileOptions::new();
            let library = device
                .new_library_with_source(include_str!("descent.metal"), &options)
                .map_err(|e| anyhow!("Metal shader compilation: {e}"))?;
            let function = library
                .get_function("descent", None)
                .map_err(|e| anyhow!("Metal function: {e}"))?;
            let pipeline = device
                .new_compute_pipeline_state_with_function(&function)
                .map_err(|e| anyhow!("Metal pipeline: {e}"))?;
            let group_size = (4 * pipeline.thread_execution_width())
                .min(pipeline.max_total_threads_per_threadgroup());
            let queue = device.new_command_queue();
            Ok(Self {
                device,
                queue,
                pipeline,
                group_size,
            })
        })
    }

    pub fn name(&self) -> &str {
        self.device.name()
    }

    pub fn scan(
        &self,
        window: Window<'_>,
        steps: u32,
        learn_bits: u32,
        pool: &rayon::ThreadPool,
    ) -> Result<OrbitResults> {
        ensure!(
            learn_bits <= 32 && learn_bits <= steps,
            "invalid Metal learning depth"
        );
        let slots = window.slots();
        let mut dispatches = slots
            .clone()
            .step_by(LANES_PER_DISPATCH as usize)
            .map(|first| first..slots.end.min(first + LANES_PER_DISPATCH));
        let Some(first) = dispatches.next() else {
            return Ok(OrbitResults::default());
        };
        let mode = MTLResourceOptions::StorageModeShared;
        let residues = self.device.new_buffer_with_data(
            window.residues.as_ptr().cast(),
            size_of_val(window.residues) as u64,
            mode,
        );
        let new_buffer = || ResultBuffer::new(self.device.new_buffer(LANES_PER_DISPATCH, mode));
        let mut current = new_buffer();
        let mut next = new_buffer();
        let mut outcome = OrbitResults::default();
        let mut collect_results = |buffer: &mut ResultBuffer| -> Result<()> {
            let (first, results) = buffer.results()?;
            let mut replay = Vec::new();
            for (index, &code) in results.iter().enumerate() {
                if code & !2 == 1 {
                    // Both successful statuses share a bit so mixed results need one fast path.
                    outcome.preimage_sieved += u64::from(code >> 1);
                } else if code == 2 {
                    replay.push(window.at(first + index as u64));
                } else if code == 5 && learn_bits != 0 {
                    let n = window.at(first + index as u64);
                    outcome.learning_samples.push((n & ((1u128 << learn_bits) - 1)) as u32);
                } else {
                    anyhow::bail!(
                        "invalid Metal status {code} at slot {}",
                        first + index as u64
                    );
                }
            }
            outcome.exact_replays += replay.len() as u64;
            let unresolved: Vec<_> = pool.install(|| {
                replay
                    .into_par_iter()
                    .filter(|&n| !descends(n, steps))
                    .collect()
            });
            for n in unresolved {
                push_pending(&mut outcome.unresolved, n)?;
            }
            Ok(())
        };
        // Sample the first dispatch only, bounding the learning output per block.
        self.submit(window, steps, &residues, &mut current, first, learn_bits)?;
        for slots in dispatches {
            // Submit to the other buffer before waiting for and reading the current one.
            self.submit(window, steps, &residues, &mut next, slots, 0)?;
            collect_results(&mut current)?;
            std::mem::swap(&mut current, &mut next);
        }
        collect_results(&mut current)?;
        ensure!(
            window.preimage_modulus != 0 || outcome.preimage_sieved == 0,
            "unexpected Metal preimage result"
        );
        Ok(outcome)
    }

    fn submit(
        &self,
        window: Window<'_>,
        steps: u32,
        residues: &Buffer,
        result_buffer: &mut ResultBuffer,
        slots: Range<u64>,
        learn_bits: u32,
    ) -> Result<()> {
        ensure!(
            result_buffer.dispatch.is_none(),
            "Metal result buffer is still in use"
        );
        let len = slots.end - slots.start;
        let pointer = result_buffer.flags.contents().cast::<u8>();
        ensure!(
            !pointer.is_null(),
            "could not allocate a Metal result buffer"
        );
        // The CPU can initialize this buffer while the GPU writes to the other one.
        unsafe { pointer.write_bytes(0, len as usize) };
        let residue_count = window.residues.len() as u64;
        let first_period = slots.start / residue_count;
        let modulus = u64::from(window.preimage_modulus);
        let (base_residue, period_residue) = if modulus != 0 {
            let stride = (1u64 << window.bits) % modulus;
            let base = ((window.base % u128::from(modulus)) as u64
                + (first_period % modulus) * stride) % modulus;
            (base, stride)
        } else {
            (0, 0)
        };
        let params: [u64; 11] = [
            window.base as u64,
            (window.base >> 64) as u64,
            first_period,
            slots.start % residue_count,
            u64::from(window.bits),
            residue_count,
            u64::from(steps),
            base_residue,
            period_residue,
            modulus,
            u64::from(learn_bits),
        ];
        let command = autoreleasepool(|| {
            let command = self.queue.new_command_buffer().to_owned();
            let encoder = command.new_compute_command_encoder();
            encoder.set_compute_pipeline_state(&self.pipeline);
            encoder.set_buffer(0, Some(residues), 0);
            encoder.set_buffer(1, Some(&result_buffer.flags), 0);
            encoder.set_bytes(
                2,
                size_of_val(&params) as u64,
                params.as_ptr().cast::<c_void>(),
            );
            encoder.set_bytes(
                3,
                size_of_val(&PREIMAGE_MASK) as u64,
                PREIMAGE_MASK.as_ptr().cast::<c_void>(),
            );
            encoder.dispatch_threads(MTLSize::new(len, 1, 1), MTLSize::new(self.group_size, 1, 1));
            encoder.end_encoding();
            command.commit();
            command
        });
        result_buffer.dispatch = Some((command, slots));
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::descent::{Sieve, SieveKind};

    #[test]
    #[ignore = "requires a Metal device"]
    fn matches_cpu_on_edges_overflow_and_partial_dispatches() {
        let gpu = Gpu::new().unwrap();
        let pool = rayon::ThreadPoolBuilder::new().build().unwrap();
        let sieve = Sieve::new(10).unwrap();
        let combined = Sieve::with_kind(10, SieveKind::Inductive).unwrap();
        let extended = Sieve::with_kind(10, SieveKind::Extended).unwrap();
        let merged = Sieve::with_kind(17, SieveKind::PreimageMerging).unwrap();
        let direct = Sieve::new(0).unwrap();
        let cases = [
            (sieve.window(251, 271).unwrap(), 9),
            (sieve.window((1 << 71) + 1, (1 << 71) + 41_337).unwrap(), 50),
            (direct.window(u128::MAX - 1_023, u128::MAX).unwrap(), 192),
            (combined.window(u128::MAX - 1_023, u128::MAX).unwrap(), 192),
            (combined.window((1 << 71) + 3, (1 << 71) + 41_337).unwrap(), 50),
            (extended.window(u128::MAX - 1_023, u128::MAX).unwrap(), 192),
            (extended.window((1 << 71) + 3, (1 << 71) + 41_337).unwrap(), 50),
            (merged.window((1 << 71) + 3, (1 << 71) + 41_337).unwrap(), 50),
            (
                sieve
                    .window((1 << 71) + 17, (1 << 71) + (1 << 24) + 31)
                    .unwrap(),
                10_000,
            ),
        ];
        for (window, budget) in cases {
            let mut got = gpu.scan(window, budget, 0, &pool).unwrap();
            let mut expected = window.scan_cpu(budget).unwrap();
            assert_eq!(got.preimage_sieved, expected.preimage_sieved);
            assert!(got.exact_replays >= got.unresolved.len() as u64);
            if window.base > u128::MAX - 2_000 && window.preimage_modulus == 0 {
                assert!(got.exact_replays > 0);
            }
            got.unresolved.sort_unstable();
            expected.unresolved.sort_unstable();
            assert_eq!(got.unresolved, expected.unresolved);
        }
    }

    #[test]
    #[ignore = "requires a Metal device"]
    fn matches_cpu_when_reusing_a_result_buffer() {
        let gpu = Gpu::new().unwrap();
        let pool = rayon::ThreadPoolBuilder::new().build().unwrap();
        let sieve = Sieve::new(10).unwrap();
        let base = 1 << 71;
        let window = sieve
            .window(base + 17, base + (1 << 25) + (1 << 19) + 31)
            .unwrap();
        let candidates = window.candidates();
        assert!(candidates > 2 * LANES_PER_DISPATCH && candidates < 3 * LANES_PER_DISPATCH);

        let budget = 96;
        let mut got = gpu.scan(window, budget, 0, &pool).unwrap();
        let mut expected = window.scan_cpu(budget).unwrap();
        assert!(!expected.unresolved.is_empty());
        assert_eq!(got.exact_replays, expected.unresolved.len() as u64);
        got.unresolved.sort_unstable();
        expected.unresolved.sort_unstable();
        assert_eq!(got.unresolved, expected.unresolved);
    }

    #[test]
    #[ignore = "requires a Metal device"]
    fn reports_samples_at_the_first_deeper_prefix() {
        let gpu = Gpu::new().unwrap();
        let pool = rayon::ThreadPoolBuilder::new().build().unwrap();
        let sieve = Sieve::new(4).unwrap();
        let window = sieve.window(32, 160).unwrap();
        let mut result = gpu.scan(window, 1000, 5, &pool).unwrap();
        assert!(result.unresolved.is_empty());
        result.learning_samples.sort_unstable();
        result.learning_samples.dedup();
        assert_eq!(result.learning_samples, [11, 23]);
        assert!(result.learning_samples.iter().all(|&r| sieve.certifies_class(5, r)));
    }
}
