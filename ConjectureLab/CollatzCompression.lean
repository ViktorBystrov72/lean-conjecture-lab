module

public import ConjectureLab.CollatzRunBounds
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A finite reciprocal bound on injective shortcut orbits

This is an elementary instance of the parity compression method for
Collatz orbit sets. The constants are chosen for a short proof. A whole
finite collection of orbit states can be charged to its binary blocks
whenever advancing by a common number of steps preserves distinctness.
-/

@[expose] public section
namespace ConjectureLab.Collatz
open Finset

/-- Two extensions of the same binary word differ in the final parity. -/
theorem parity_weight_pair (k x : ℕ) :
    2 ^ oddSteps (k+1) x + 2 ^ oddSteps (k+1) (2 ^ k + x) =
      3 * 2 ^ oddSteps k x := by
  have h : 3 ^ oddSteps k x % 2 = 1 := by rw [Nat.pow_mod]; simp
  rw [oddSteps_add k 1, oddSteps_add k 1, ← Nat.mul_one (2 ^ k),
    oddSteps_affine, orbit_shortcut_affine, Nat.mul_one (3 ^ _)]
  simp only [oddSteps, Nat.zero_add, Nat.pow_add]
  split <;> split <;> norm_num <;> omega

/-- Weight each start by two for each odd decision. Every complete binary
block of width 2^k then has total weight 3^k. -/
theorem parity_weight_sum (k : ℕ) :
    ∑ x ∈ range (2 ^ k), 2 ^ oddSteps k x = 3 ^ k := by
  induction k with
  | zero => simp [oddSteps]
  | succ k ih =>
    rw [Nat.pow_succ 2, Nat.mul_two, sum_range_add, ← sum_add_distrib]
    simp_rw [parity_weight_pair]
    rw [← mul_sum, ih, pow_succ']

theorem parity_weight_blocks (k B : ℕ) :
    ∑ x ∈ range (2 ^ k * B), 2 ^ oddSteps k x = 3 ^ k * B := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Nat.mul_succ, sum_range_add, ih, Nat.mul_succ]
    simp_rw [oddSteps_affine]
    rw [parity_weight_sum]

/-- A synchronous transversal, with a free threshold for the odd count. -/
theorem shortcut_compression {s : Finset ℕ} {k B : ℕ}
    (small : ∀ x ∈ s, x < 2 ^ k * B) (inj : Set.InjOn (orbit shortcut k) ↑s)
    (a : ℕ) :
    2 ^ a * s.card ≤ (2 ^ a * 3 ^ a + 3 ^ k) * B := by
  let p := fun x => oddSteps k x ≤ a
  have low : (s.filter p).card ≤ 3 ^ a * B := by
    rw [← card_range (3 ^ a * B)]
    apply card_le_card_of_injOn (orbit shortcut k)
    · intro x hx
      obtain ⟨mem, le⟩ := mem_filter.mp hx
      exact mem_range.mpr (Nat.lt_of_lt_of_le (shortcut_block_lt (small x mem))
        (Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide) le)))
    · exact inj.mono (filter_subset _ _)
  have high : 2 ^ a * (s.filter (fun x => ¬p x)).card ≤ 3 ^ k * B := by
    rw [← parity_weight_blocks k B]
    calc
      _ = ∑ _x ∈ s.filter (fun x => ¬p x), 2 ^ a := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ s.filter (fun x => ¬p x), 2 ^ oddSteps k x := by
        apply sum_le_sum
        intro x hx
        have h : ¬oddSteps k x ≤ a := (mem_filter.mp hx).2
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := sum_le_sum_of_subset fun x hx => mem_range.mpr (small x (mem_filter.mp hx).1)
  rw [← card_filter_add_card_filter_not (s := s) p, Nat.mul_add, Nat.add_mul,
    Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ low) high

/-- An orbit has no repeated state. -/
def InjectiveOrbit (n : ℕ) : Prop :=
  Function.Injective (fun t => orbit shortcut t n)

theorem InjectiveOrbit.tail {n : ℕ} (inj : InjectiveOrbit n) (i : ℕ) :
    InjectiveOrbit (orbit shortcut i n) := by
  intro a b h
  apply Nat.add_left_cancel (n := i)
  apply inj
  simpa only [shortcut_orbit_add] using h

/-- With k = 5d and a = 3d the two terms in the threshold bound
become 216^d and 243^d. Both are smaller than the volume factor 256^d. -/
theorem orbit_block_count {n d : ℕ} (inj : InjectiveOrbit n)
    (s : Finset ℕ) (small : ∀ i ∈ s, orbit shortcut i n < 32 ^ (d+1)) :
    8 ^ d * s.card ≤ 64 * 243 ^ d := by
  let f := fun i => orbit shortcut i n
  have bound : ∀ x ∈ s.image f, x < 2 ^ (5*d) * 32 := by
    rw [pow_mul]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact (small i hi).trans_eq (pow_succ 32 d)
  have sep : Set.InjOn (orbit shortcut (5*d)) ↑(s.image f) := by
    intro x hx y hy h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    have same : i + 5*d = j + 5*d := inj (by
      simp only [shortcut_orbit_add]
      exact h)
    rw [Nat.add_right_cancel same]
  have result := shortcut_compression bound sep (3*d)
  rw [card_image_of_injective s (show Function.Injective f from inj),
    pow_mul, pow_mul, pow_mul, ← mul_pow] at result
  change 8 ^ d * s.card ≤ (216 ^ d + 243 ^ d) * 32 at result
  have := Nat.pow_le_pow_left (show 216 ≤ 243 by decide) d
  omega

/-- A local counting hypothesis that can also be used with a fixed
rational denominator and a negative starting value. -/
def SparseTrace (y : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (s : Finset ℕ), (∀ i ∈ s, y i < 32 ^ (d+1)) →
    8 ^ d * s.card ≤ 64 * 243 ^ d

theorem InjectiveOrbit.sparse {n : ℕ} (inj : InjectiveOrbit n) :
    SparseTrace (fun i => orbit shortcut i n) :=
  fun _ _ h => orbit_block_count inj _ h

/-- Reciprocal charge of one geometric shell. -/
theorem SparseTrace.block_charge {y : ℕ → ℕ} {d : ℕ} (bound : SparseTrace y)
    (s : Finset ℕ) (low : ∀ i ∈ s, 32 ^ d ≤ y i)
    (high : ∀ i ∈ s, y i < 32 ^ (d+1)) :
    ∑ i ∈ s, (1 : ℝ) / (y i + (1 : ℝ)) ≤ 64 * (243/256 : ℝ) ^ d := by
  have count : (8 : ℝ) ^ d * s.card ≤ 64 * 243 ^ d := by
    exact_mod_cast bound d s high
  calc
    _ ≤ ∑ _i ∈ s, (1 : ℝ) / 32 ^ d := by
      apply sum_le_sum
      intro i hi
      have le : (32 : ℝ) ^ d ≤ y i := by exact_mod_cast low i hi
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    _ = (s.card : ℝ) / 32 ^ d := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
        show (256 : ℝ) = 32 * 8 by norm_num, mul_pow]
      calc
        _ = (8 ^ d * (s.card : ℝ)) * 32 ^ d := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right count (by positivity)

private theorem SparseTrace.tail_truncated {y : ℕ → ℕ} (bound : SparseTrace y) (r d : ℕ)
    (s : Finset ℕ) (low : ∀ i ∈ s, 32 ^ d ≤ y i)
    (high : ∀ i ∈ s, y i < 32 ^ (d+r)) :
    ∑ i ∈ s, (1 : ℝ) / (y i + (1 : ℝ)) ≤ 1300 * (243/256 : ℝ) ^ d := by
  induction r generalizing d s with
  | zero =>
    have empty : s = ∅ := eq_empty_of_forall_notMem fun i hi =>
      (Nat.not_lt_of_ge (low i hi)) (high i hi)
    rw [empty, sum_empty]
    positivity
  | succ r ih =>
    let p := fun i => y i < 32 ^ (d+1)
    rw [← sum_filter_add_sum_filter_not s p]
    have first := bound.block_charge (d := d) (s.filter p)
      (fun i hi => low i (mem_filter.mp hi).1) (fun _ hi => (mem_filter.mp hi).2)
    have rest := ih (d+1) (s.filter (fun i => ¬p i))
      (fun _ hi => le_of_not_gt (mem_filter.mp hi).2)
      (fun i hi => by
        rw [show d + 1 + r = d + (r+1) by omega]
        exact high i (mem_filter.mp hi).1)
    apply le_trans (add_le_add first rest)
    rw [pow_succ]
    linarith [show 0 ≤ (243/256 : ℝ) ^ d by positivity]

/-- The same geometric tail bound works for *every* finite selection
of times above the floor. There is no dependence on its last time. -/
theorem SparseTrace.reciprocal_tail {y : ℕ → ℕ} {d : ℕ} (bound : SparseTrace y)
    (s : Finset ℕ) (low : ∀ i ∈ s, 32 ^ d ≤ y i) :
    ∑ i ∈ s, (1 : ℝ) / (y i + (1 : ℝ)) ≤ 1300 * (243/256 : ℝ) ^ d := by
  let r := s.sup (fun i => y i)
  apply bound.tail_truncated r d s low
  intro i hi
  have le : y i ≤ r := le_sup (f := fun i => y i) hi
  exact Nat.lt_of_le_of_lt (Nat.le_trans le (Nat.le_add_left r d)) (Nat.lt_pow_self (by decide))

/-- Reciprocal charge of one geometric shell. -/
theorem orbit_block_charge {n d : ℕ} (inj : InjectiveOrbit n)
    (s : Finset ℕ) (low : ∀ i ∈ s, 32 ^ d ≤ orbit shortcut i n)
    (high : ∀ i ∈ s, orbit shortcut i n < 32 ^ (d+1)) :
    ∑ i ∈ s, (1 : ℝ) / (orbit shortcut i n + (1 : ℝ)) ≤ 64 * (243/256 : ℝ) ^ d := by
  exact inj.sparse.block_charge s low high

/-- The same geometric tail bound works for *every* finite selection
of times above the floor. There is no dependence on its last time. -/
theorem orbit_reciprocal_tail {n d : ℕ} (inj : InjectiveOrbit n)
    (s : Finset ℕ) (low : ∀ i ∈ s, 32 ^ d ≤ orbit shortcut i n) :
    ∑ i ∈ s, (1 : ℝ) / (orbit shortcut i n + (1 : ℝ)) ≤ 1300 * (243/256 : ℝ) ^ d := by
  exact inj.sparse.reciprocal_tail s low

theorem shortcut_positive {n : ℕ} (pos : 0 < n) (i : ℕ) : 0 < orbit shortcut i n := by
  induction i with
  | zero => exact pos
  | succ i ih =>
    rw [shortcut_orbit_add i 1]
    change 0 < shortcut (orbit shortcut i n)
    rw [shortcut]
    split <;> omega

/-- In particular, all partial sums are bounded by one absolute constant. -/
theorem orbit_reciprocal_sum {n : ℕ} (pos : 0 < n) (inj : InjectiveOrbit n)
    (t : ℕ) :
    ∑ i ∈ range t, (1 : ℝ) / (orbit shortcut i n + (1 : ℝ)) ≤ 1300 := by
  simpa using orbit_reciprocal_tail (d := 0) inj (range t) (fun i _ => shortcut_positive pos i)

end ConjectureLab.Collatz
