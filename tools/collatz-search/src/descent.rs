use anyhow::{Result, ensure};
use num_bigint::BigUint;
use rayon::prelude::*;
use serde::Serialize;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::io::{self, BufWriter, Write};

pub const MAX_BLOCK_BITS: u32 = 40;
pub const MAX_SIEVE_BITS: u32 = 32;
pub const MAX_PENDING: usize = 65_536;

pub fn shortcut_big(value: &mut BigUint) {
    if value.bit(0) {
        *value += (&*value >> 1u32) + 1u32;
    } else {
        *value >>= 1u32;
    }
}

pub fn descends(start: u128, mut steps: u32) -> bool {
    let mut value = start;
    while steps > 0 {
        if value & 1 != 0 {
            if let Some(next) = value.checked_add((value >> 1) + 1) {
                value = next;
                steps -= 1;
            } else {
                let mut large = BigUint::from(value);
                let target = BigUint::from(start);
                for _ in 0..steps {
                    shortcut_big(&mut large);
                    if large < target {
                        return true;
                    }
                }
                return false;
            }
        } else {
            let shift = value.trailing_zeros().min(steps);
            value >>= shift;
            steps -= shift;
        }
        if value < start {
            return true;
        }
    }
    false
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum SieveKind {
    Descent,
    Inductive,
    Extended,
    PreimageMerging,
}

impl SieveKind {
    pub fn label(self) -> &'static str {
        match self {
            Self::Descent => "descent",
            Self::Inductive => "combined",
            Self::Extended => "combined-729",
            Self::PreimageMerging => "combined-preimages",
        }
    }
}

const PREIMAGE_MODULUS: u32 = 729;
const PREIMAGE_MODULI: [u32; 7] = [1, 3, 9, 27, 81, 243, PREIMAGE_MODULUS];
const PREIMAGE_LEVELS: usize = PREIMAGE_MODULI.len();
const PREIMAGE_WORDS: usize = PREIMAGE_MODULUS.div_ceil(32) as usize;
const PREIMAGES: [[Preimage; PREIMAGE_MODULUS as usize]; PREIMAGE_LEVELS] = build_preimages();
pub const PREIMAGE_MASK: [u32; PREIMAGE_WORDS] = build_preimage_mask();

#[derive(Clone, Copy)]
struct Preimage {
    first: u16,
    stride: u16,
}

const fn build_preimages() -> [[Preimage; PREIMAGE_MODULUS as usize]; PREIMAGE_LEVELS] {
    let mut tables = [[Preimage { first: 0, stride: 0 }; PREIMAGE_MODULUS as usize]; PREIMAGE_LEVELS];
    // The uniform smaller-preimage condition requires 2^steps < 3^odd <= 729.
    let mut steps = 1;
    while steps <= 9 {
        let period = 1 << steps;
        let mut residue = 1;
        while residue < period {
            let mut value = residue;
            let mut multiplier = 1;
            let mut step = 0;
            while step < steps {
                if value & 1 == 0 {
                    value /= 2;
                } else {
                    value = (3 * value + 1) / 2;
                    multiplier *= 3;
                }
                step += 1;
            }
            // T^steps(period*q + residue) = multiplier*q + value.
            // The preimage is smaller for every q >= 0 in this class.
            if multiplier <= PREIMAGE_MODULUS
                && multiplier > period
                && value > residue
                && value < multiplier
            {
                let mut depth = 1;
                while depth < PREIMAGE_LEVELS {
                    let modulus = PREIMAGE_MODULI[depth];
                    if multiplier <= modulus {
                        let stride = (period * (modulus / multiplier)) as u16;
                        let mut r = value;
                        while r < modulus {
                            let first = (residue + period * ((r - value) / multiplier)) as u16;
                            let entry = &mut tables[depth][r as usize];
                            if entry.stride == 0
                                || stride < entry.stride
                                || (stride == entry.stride && first < entry.first)
                            {
                                *entry = Preimage { first, stride };
                            }
                            r += multiplier;
                        }
                    }
                    depth += 1;
                }
            }
            residue += 1;
        }
        steps += 1;
    }
    tables
}

const fn build_preimage_mask() -> [u32; PREIMAGE_WORDS] {
    let mut mask = [0; PREIMAGE_WORDS];
    let mut r = 0;
    while r < PREIMAGE_MODULUS {
        if PREIMAGES[PREIMAGE_LEVELS - 1][r as usize].stride != 0 {
            mask[(r / 32) as usize] |= 1 << (r % 32);
        }
        r += 1;
    }
    mask
}

pub fn preimage_excluded(residue: u32) -> bool {
    PREIMAGE_MASK[(residue / 32) as usize] & (1 << (residue % 32)) != 0
}

pub struct Sieve {
    bits: u32,
    kind: SieveKind,
    survivors: Vec<u32>,
}

impl Sieve {
    pub fn new(bits: u32) -> Result<Self> {
        Self::with_kind(bits, SieveKind::Descent)
    }

    pub fn with_kind(bits: u32, kind: SieveKind) -> Result<Self> {
        let mut sieve = Self {
            bits: 0,
            kind,
            survivors: vec![0],
        };
        sieve.extend_to(bits)?;
        Ok(sieve)
    }

    pub fn extend_to(&mut self, bits: u32) -> Result<()> {
        ensure!(
            self.bits <= bits && bits <= MAX_SIEVE_BITS,
            "sieve bits must be between {} and {MAX_SIEVE_BITS}",
            self.bits
        );
        for depth in self.bits + 1..=bits {
            let half_period = 1u32 << (depth - 1);
            let period = 2 * u64::from(half_period);
            // Each rejected parent already supplies a smaller witness for both subclasses.
            self.survivors = self
                .survivors
                .par_iter()
                .flat_map_iter(|&r| [r, r + half_period])
                .filter(|&r| !has_uniform_reduction(period, r, depth, self.kind))
                .collect();
        }
        self.bits = bits;
        // GPU dispatch and partial-window counts both depend on residue order.
        self.survivors.par_sort_unstable();
        Ok(())
    }

    pub fn residue_count(&self) -> usize {
        self.survivors.len()
    }

    pub fn bits(&self) -> u32 {
        self.bits
    }

    pub fn kind(&self) -> SieveKind {
        self.kind
    }

    pub fn refine_kind(&mut self, kind: SieveKind) -> Result<()> {
        ensure!(self.kind <= kind, "sieve refinement must retain earlier rules");
        self.kind = kind;
        let period = 1u64 << self.bits;
        self.survivors = self
            .survivors
            .par_iter()
            .copied()
            .filter(|&r| !has_uniform_reduction(period, r, self.bits, self.kind))
            .collect();
        Ok(())
    }

    pub fn preimage_modulus(&self) -> u32 {
        match (self.bits, self.kind) {
            (0, _) | (_, SieveKind::Descent) => 0,
            (_, SieveKind::Inductive) => 9,
            (_, SieveKind::Extended | SieveKind::PreimageMerging) => PREIMAGE_MODULUS,
        }
    }

    pub fn certifies_class(&self, bits: u32, residue: u32) -> bool {
        has_uniform_reduction(1u64 << bits, residue, bits, self.kind)
    }

    fn checksum(&self) -> u64 {
        let mut hasher = DefaultHasher::new();
        self.bits.hash(&mut hasher);
        if self.kind != SieveKind::Descent {
            self.kind.label().hash(&mut hasher);
        }
        self.survivors.hash(&mut hasher);
        hasher.finish()
    }

    pub fn from_cache(bits: u32, kind: SieveKind, contents: &[u8]) -> Option<Self> {
        let (checksum, contents) = contents.split_first_chunk::<8>()?;
        let (records, tail) = contents.as_chunks::<4>();
        let period = 1u64 << bits;
        if !tail.is_empty() || records.is_empty() || records.len() as u64 > period {
            return None;
        }
        let survivors: Vec<_> = records.iter().copied().map(u32::from_le_bytes).collect();
        if !survivors.windows(2).all(|pair| pair[0] < pair[1])
            || u64::from(*survivors.last()?) >= period
        {
            return None;
        }
        let sieve = Self {
            bits,
            kind,
            survivors,
        };
        (sieve.checksum() == u64::from_le_bytes(*checksum)).then_some(sieve)
    }

    pub fn write_cache(&self, file: impl Write) -> io::Result<()> {
        let mut file = BufWriter::new(file);
        file.write_all(&self.checksum().to_le_bytes())?;
        for &residue in &self.survivors {
            file.write_all(&residue.to_le_bytes())?;
        }
        file.flush()
    }

    pub fn window(&self, start: u128, stop: u128) -> Result<Window<'_>> {
        ensure!(start >= 2 && stop > start, "need 2 <= start < stop");
        ensure!(
            stop - start <= 1 << MAX_BLOCK_BITS,
            "split this range into blocks of at most 2^{MAX_BLOCK_BITS}"
        );
        let (bits, residues) = if start >= 1 << self.bits {
            (self.bits, self.survivors.as_slice())
        } else {
            // Below the first full period the sieve's descent guarantee does not apply.
            (0, [0].as_slice())
        };
        let period = 1u64 << bits;
        let base = start & !(u128::from(period) - 1);
        Ok(Window {
            base,
            lo: (start - base) as u64,
            hi: (stop - base) as u64,
            bits,
            residues,
            preimage_modulus: self.preimage_modulus(),
        })
    }
}

fn has_uniform_reduction(period: u64, residue: u32, bits: u32, kind: SieveKind) -> bool {
    let start = period + u64::from(residue);
    let mut value = start;
    let mut multiplier = 1;
    let merging = kind != SieveKind::Descent;
    let mut odd_steps = 0;
    let mut even_run = 0;
    let mut odd_even_even = false;
    for step in 0..bits {
        let denominator = 1u64 << (step + 1);
        if value & 1 == 0 {
            value >>= 1;
            even_run += 1;
            if odd_even_even && even_run == 2 {
                return true;
            }
        } else {
            if merging {
                if even_run > 0 {
                    odd_even_even = false;
                }
                // Angeltveit 2.4. Remember a smaller (value - 1) / 2 whose
                // relative size stays below the start throughout the class.
                odd_even_even |= value > 1 && value / 2 < start && multiplier <= denominator;
            }
            even_run = 0;
            value += (value >> 1) + 1;
            multiplier *= 3;
            odd_steps = (odd_steps + 1).min(PREIMAGE_LEVELS - 1);
        }
        // On this residue class the first depth branches are fixed. The difference
        // T^depth(n) - n decreases with n when 3^r < 2^depth.
        if multiplier < denominator && value < start {
            return true;
        }
        // Angeltveit 2.3. An odd step makes value modulo 3 constant in the class.
        // The smaller predecessor's slope is 2/3 of the slope of value.
        if merging
            && multiplier > 1
            && value % 3 == 2
            && 2 * multiplier <= 3 * denominator
            && (2 * value - 1) / 3 < start
        {
            return true;
        }
        // With two odd steps, the residue modulo 9 is also fixed throughout the class.
        if kind >= SieveKind::Extended && multiplier >= 9 {
            let scale = match value % 9 {
                4 => 8,
                8 => 4,
                _ => 0,
            };
            if scale != 0
                && scale * multiplier <= 9 * denominator
                && (scale * value - 5) / 9 < start
            {
                return true;
            }
        }
        // For y = value, Q divides the forward multiplier and fixes y modulo Q.
        // The inverse branch m = stride * (y / Q) + first is valid for the class.
        if kind == SieveKind::PreimageMerging && odd_steps != 0 {
            let modulus = u64::from(PREIMAGE_MODULI[odd_steps]);
            let rule = PREIMAGES[odd_steps][(value % modulus) as usize];
            let stride = u64::from(rule.stride);
            if stride != 0
                && stride * multiplier <= modulus * denominator
                && stride * (value / modulus) + u64::from(rule.first) < start
            {
                return true;
            }
        }
    }
    false
}

#[derive(Clone, Copy)]
pub struct Window<'a> {
    pub base: u128,
    pub lo: u64,
    pub hi: u64,
    pub bits: u32,
    pub residues: &'a [u32],
    pub preimage_modulus: u32,
}

#[derive(Default)]
pub struct OrbitResults {
    pub unresolved: Vec<u128>,
    pub exact_replays: u64,
    pub preimage_sieved: u64,
    pub learning_samples: Vec<u32>,
}

impl Window<'_> {
    fn count_before(&self, offset: u64) -> u64 {
        let remainder = offset & ((1 << self.bits) - 1);
        (offset >> self.bits) * self.residues.len() as u64
            + self.residues.partition_point(|&r| u64::from(r) < remainder) as u64
    }

    pub fn candidates(&self) -> u64 {
        self.count_before(self.hi) - self.count_before(self.lo)
    }

    pub fn slots(&self) -> std::ops::Range<u64> {
        self.count_before(self.lo)..self.count_before(self.hi)
    }

    pub fn at(&self, index: u64) -> u128 {
        let len = self.residues.len() as u64;
        let offset =
            ((index / len) << self.bits) + u64::from(self.residues[(index % len) as usize]);
        self.base + u128::from(offset)
    }

    pub fn scan_cpu(&self, steps: u32) -> Result<OrbitResults> {
        self.slots()
            .into_par_iter()
            .try_fold(OrbitResults::default, |mut results, index| {
                let n = self.at(index);
                let excluded = match self.preimage_modulus {
                    PREIMAGE_MODULUS => preimage_excluded((n % u128::from(PREIMAGE_MODULUS)) as u32),
                    9 => preimage_excluded((n % 9) as u32),
                    _ => false,
                };
                if excluded {
                    results.preimage_sieved += 1;
                } else if !descends(n, steps) {
                    push_pending(&mut results.unresolved, n)?;
                }
                Ok(results)
            })
            .try_reduce(OrbitResults::default, |mut left, mut right| {
                ensure!(
                    left.unresolved.len() + right.unresolved.len() <= MAX_PENDING,
                    "{PENDING_LIMIT}"
                );
                left.unresolved.append(&mut right.unresolved);
                left.preimage_sieved += right.preimage_sieved;
                Ok(left)
            })
    }
}

const PENDING_LIMIT: &str =
    "too many unresolved starts; increase the step budget or use smaller blocks";

pub fn push_pending(pending: &mut Vec<u128>, n: u128) -> Result<()> {
    ensure!(pending.len() < MAX_PENDING, "{PENDING_LIMIT}");
    pending.push(n);
    Ok(())
}

#[derive(Debug, Serialize)]
pub struct Block {
    pub from: String,
    pub to_exclusive: String,
    pub sieved: u64,
    pub orbit_checks: u64,
    pub exact_replays: u64,
    pub unresolved: Vec<String>,
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    fn reference(start: u128, limit: u32) -> bool {
        let n = BigUint::from(start);
        let mut x = n.clone();
        for _ in 0..limit {
            x = if x.bit(0) {
                (3u32 * &x + 1u32) / 2u32
            } else {
                x / 2u32
            };
            if x < n {
                return true;
            }
        }
        false
    }

    #[test]
    fn partial_windows_and_sieve_certificates() {
        let sieve = Sieve::new(8).unwrap();
        for (lo, hi) in [
            (2, 320),
            (259, 778),
            (1021, 3075),
            (1 << 71, (1 << 71) + 1001),
        ] {
            let window = sieve.window(lo, hi).unwrap();
            let candidates: BTreeSet<_> = window.slots().map(|i| window.at(i)).collect();
            assert_eq!(candidates.len() as u64, window.candidates());
            assert!(candidates.iter().all(|&n| n >= lo && n < hi));
            for n in lo..hi {
                if !candidates.contains(&n) {
                    assert!(reference(n, 8), "sieved {n}");
                }
            }
        }
    }

    #[test]
    fn incremental_sieve_matches_elsenhans_and_direct_construction() {
        let mut sieve = Sieve::new(5).unwrap();
        assert_eq!(sieve.survivors, [7, 15, 27, 31]);
        for bits in 6..=12 {
            sieve.extend_to(bits).unwrap();
            let period = 1 << bits;
            let direct: Vec<_> = (0..period)
                .filter(|&r| !has_uniform_reduction(u64::from(period), r, bits, SieveKind::Descent))
                .collect();
            assert_eq!(sieve.survivors, direct);
        }
    }

    #[test]
    fn combined_sieve_certificates_have_smaller_orbit_witnesses() {
        for (n, bits) in [(79, 6), (223, 7)] {
            let period = 1u32 << bits;
            assert!(!has_uniform_reduction(u64::from(period), n - period, bits, SieveKind::Descent));
            assert!(has_uniform_reduction(u64::from(period), n - period, bits, SieveKind::Inductive));
        }

        let bits = 8;
        let period = 1u32 << bits;
        let mut old = Sieve::new(bits).unwrap();
        for kind in [
            SieveKind::Inductive,
            SieveKind::Extended,
            SieveKind::PreimageMerging,
        ] {
            let sieve = Sieve::with_kind(bits, kind).unwrap();
            old.refine_kind(kind).unwrap();
            old.extend_to(bits).unwrap();
            assert_eq!(old.survivors, sieve.survivors);
        }
        let sieve = old;

        let mut smaller_paths = BTreeSet::new();
        for n in 1..4 * period {
            let path: Vec<_> = std::iter::successors(Some(n), |&m| {
                Some(if m % 2 == 0 { m / 2 } else { (3 * m + 1) / 2 })
            })
            .take(10)
            .collect();
            let sieved_by_table =
                n >= period && sieve.survivors.binary_search(&(n % period)).is_err();
            let sieved_by_preimage = n > 1 && preimage_excluded(n % PREIMAGE_MODULUS);
            if sieved_by_table || sieved_by_preimage {
                assert!(
                    path.iter().any(|value| smaller_paths.contains(value)),
                    "no smaller orbit witness for {n}"
                );
            }
            smaller_paths.extend(path);
        }
    }

    #[test]
    fn preimage_sieve_reproduces_published_counts() {
        assert_eq!(
            (0..9).filter(|&r| preimage_excluded(r)).collect::<Vec<_>>(),
            [2, 4, 5, 8]
        );
        assert_eq!(
            (0..PREIMAGE_MODULUS)
                .filter(|&r| preimage_excluded(r))
                .count(),
            335
        );
        assert_eq!(
            (0..PREIMAGE_MODULUS)
                .filter(|&r| preimage_excluded(r) && !preimage_excluded(r % 9))
                .collect::<Vec<_>>(),
            [10, 91, 172, 253, 334, 415, 433, 496, 577, 604, 658]
        );
    }

    #[test]
    fn preimage_tables_prove_uniform_short_paths() {
        for (&modulus, table) in PREIMAGE_MODULI.iter().zip(&PREIMAGES).skip(1) {
            let modulus = u64::from(modulus);
            for (residue, entry) in table[..modulus as usize].iter().enumerate() {
                if entry.stride == 0 {
                    continue;
                }
                let residue = residue as u64;
                let mut stride = u64::from(entry.stride);
                let mut first = u64::from(entry.first);
                assert!(first > 0 && first < residue && stride < modulus);
                let mut meeting = false;
                for _ in 0..=9 {
                    if stride == modulus && first == residue {
                        meeting = true;
                        break;
                    }
                    if stride % 2 != 0 {
                        break;
                    }
                    if first % 2 == 0 {
                        first /= 2;
                        stride /= 2;
                    } else {
                        first = (3 * first + 1) / 2;
                        stride = 3 * stride / 2;
                    }
                }
                assert!(meeting, "invalid preimage certificate modulo {modulus}, residue {residue}");
            }
        }
        for (bits, residue) in [(15, 11247), (16, 20383), (17, 3999)] {
            let period = 1u64 << bits;
            assert!(!has_uniform_reduction(period, residue, bits, SieveKind::Extended));
            assert!(has_uniform_reduction(period, residue, bits, SieveKind::PreimageMerging));
        }
    }
    #[test]
    fn shortcut_agrees_with_bigints_at_overflow_and_step_limits() {
        for n in [27, 1 << 71, (1 << 71) + 123, u128::MAX - 22, u128::MAX] {
            for limit in [1, 2, 3, 5, 100, 1_000] {
                assert_eq!(descends(n, limit), reference(n, limit), "{n} after {limit}");
            }
        }
    }
}
