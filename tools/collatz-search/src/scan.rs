use anyhow::{Result, ensure};
use clap::ValueEnum;
use rayon::prelude::*;
use rayon::{ThreadPool, ThreadPoolBuilder};
use std::time::Instant;

use crate::descent::{Block, Sieve};
#[cfg(target_os = "macos")]
use crate::gpu::Gpu;

#[derive(Clone, Copy, Debug, ValueEnum)]
pub enum Backend {
    Cpu,
    Metal,
}

impl Backend {
    pub fn label(self) -> &'static str {
        match self {
            Self::Cpu => "cpu",
            Self::Metal => "metal",
        }
    }
}

pub struct Scan {
    pool: ThreadPool,
    pub(crate) sieve: Sieve,
    #[cfg(target_os = "macos")]
    gpu: Option<Gpu>,
}

impl Scan {
    pub fn new(
        backend: Backend,
        threads: usize,
        bits: u32,
        steps: u32,
        build_sieve: impl FnOnce(u32) -> Result<Sieve> + Send,
    ) -> Result<Self> {
        ensure!(steps > 0, "step budget must be positive");
        let pool = ThreadPoolBuilder::new().num_threads(threads).build()?;
        let sieve = pool.install(|| build_sieve(bits.min(steps)))?;
        #[cfg(not(target_os = "macos"))]
        ensure!(matches!(backend, Backend::Cpu), "Metal requires macOS");
        #[cfg(target_os = "macos")]
        let gpu = match backend {
            Backend::Cpu => None,
            Backend::Metal => {
                let gpu = Gpu::new()?;
                eprintln!("Metal device: {}", gpu.name());
                Some(gpu)
            }
        };
        Ok(Self {
            pool,
            sieve,
            #[cfg(target_os = "macos")]
            gpu,
        })
    }

    pub fn refine_from_samples(&mut self, bits: u32, samples: &mut Vec<u32>) -> Result<usize> {
        if samples.is_empty() {
            return Ok(0);
        }
        samples.sort_unstable();
        samples.dedup();
        let sieve = &mut self.sieve;
        self.pool.install(|| {
            let confirmed = samples.par_iter().filter(|&&r| sieve.certifies_class(bits, r)).count();
            if confirmed > 0 {
                let previous = sieve.residue_count();
                sieve.extend_to(bits)?;
                ensure!(sieve.residue_count() < 2 * previous, "sieve refinement added no classes");
            }
            Ok(confirmed)
        })
    }

    pub fn block(
        &self,
        start: u128,
        stop: u128,
        steps: u32,
        learn_bits: u32,
    ) -> Result<(Block, f64, Vec<u32>)> {
        let began = Instant::now();
        let window = self.sieve.window(start, stop)?;
        // The Metal objects stay on the calling thread. Only CPU work is sent to Rayon.
        let cpu_result = || self.pool.install(|| window.scan_cpu(steps));
        #[cfg(target_os = "macos")]
        let result = match &self.gpu {
            Some(gpu) => gpu.scan(window, steps, learn_bits, &self.pool),
            None => cpu_result(),
        };
        #[cfg(not(target_os = "macos"))]
        let result = {
            let _ = learn_bits;
            cpu_result()
        };
        let mut result = result?;
        result.unresolved.sort_unstable();
        let orbit_checks = window.candidates() - result.preimage_sieved;
        Ok((
            Block {
                from: start.to_string(),
                to_exclusive: stop.to_string(),
                sieved: (stop - start) as u64 - orbit_checks,
                orbit_checks,
                exact_replays: result.exact_replays,
                unresolved: result.unresolved.iter().map(u128::to_string).collect(),
            },
            began.elapsed().as_secs_f64(),
            result.learning_samples,
        ))
    }
}
