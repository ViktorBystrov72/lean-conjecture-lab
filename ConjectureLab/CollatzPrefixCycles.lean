module

public import ConjectureLab.CollatzPrefixBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Recognizing cycles by two prefix histograms

On finite sets of positive integers the coincidence of the histograms
is equivalent to permutation by the shortcut map. The converse uses
the upper triangular matrix of smooth truncations with unit diagonal.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Prefixes
open Finset

open Periods

variable {s : Finset ℕ} {n p m x : ℕ}

/-- The two lists of prefixes are compared with all multiplicities. -/
def Identical (s : Finset ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → ∑ x ∈ s, binary x m = ∑ x ∈ s, hits 3 x m

private theorem inject_probe (s : Finset ℕ) (f g : ℕ → ℕ)
    (same : ∀ m ∈ s, 0 < m → ∑ x ∈ s, f x * probe x m = ∑ x ∈ s, g x * probe x m)
    (m : ℕ) (mem : m ∈ s) (hm : 0 < m) : f m = g m := by
  by_contra neq
  let bad := s.filter fun i => f i ≠ g i
  have nonempty : bad.Nonempty := ⟨m, mem_filter.mpr ⟨mem, neq⟩⟩
  let j := bad.max' nonempty
  have hj : j ∈ s ∧ f j ≠ g j := mem_filter.mp (max'_mem bad nonempty)
  have pos : 0 < j := hm.trans_le (le_max' bad m (mem_filter.mpr ⟨mem, neq⟩))
  have rest : ∑ x ∈ s.erase j, f x * probe x j = ∑ x ∈ s.erase j, g x * probe x j := by
    refine sum_congr rfl fun i hi => ?_
    by_cases eq : f i = g i
    · rw [eq]
    obtain ⟨ne, hs⟩ := mem_erase.mp hi
    have lt : i < j := lt_of_le_of_ne (le_max' bad i (mem_filter.mpr ⟨hs, eq⟩)) ne
    rw [probe_small lt, Nat.mul_zero, Nat.mul_zero]
  have sum := same j hj.1 pos
  rw [← add_sum_erase _ _ hj.1, ← add_sum_erase s (fun x => g x * probe x j) hj.1,
    rest, probe_self pos, Nat.mul_one, Nat.mul_one] at sum
  exact hj.2 (Nat.add_right_cancel sum)

private def countAt (s : Finset ℕ) (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  (s.filter fun i => f i = x).card

private theorem lift_count {t : Finset ℕ} {f : ℕ → ℕ}
    (inside : ∀ i ∈ s, f i ∈ t) (m : ℕ) :
    ∑ x ∈ t, countAt s f x * probe x m = ∑ i ∈ s, probe (f i) m := by
  simpa only [countAt, sum_const, smul_eq_mul] using
    sum_fiberwise_of_maps_to' inside (fun x => probe x m)

theorem identical_iff (pos : ∀ x ∈ s, 0 < x) :
    Identical s ↔ s.image shortcut = s := by
  have totals (m : ℕ) (hm : 0 < m) :
      (∑ x ∈ s, probe x m) + ∑ x ∈ s, binary x m =
      (∑ x ∈ s, hits 3 x m) + ∑ x ∈ s, probe (shortcut x) m := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => exchange hm x
  constructor
  · intro eq
    let t := s ∪ s.image shortcut
    have a : ∀ x ∈ s, id x ∈ t := fun _ hx => mem_union_left _ hx
    have b : ∀ x ∈ s, shortcut x ∈ t := fun _ hx => mem_union_right _ (mem_image_of_mem _ hx)
    have same (m : ℕ) (_ : m ∈ t) (hm : 0 < m) :
        ∑ x ∈ t, countAt s id x * probe x m =
        ∑ x ∈ t, countAt s shortcut x * probe x m := by
      rw [lift_count a, lift_count b]
      have h := totals m hm
      rw [eq m hm, Nat.add_comm] at h
      exact Nat.add_left_cancel h
    apply Eq.symm
    apply eq_of_subset_of_card_le _ card_image_le
    intro i hi
    have ident := inject_probe t _ _ same i (a i hi) (pos i hi)
    have nonempty : 0 < countAt s shortcut i := by
      rw [← ident]
      exact card_pos.mpr ⟨i, mem_filter.mpr ⟨hi,rfl⟩⟩
    obtain ⟨x,hx⟩ := card_pos.mp nonempty
    exact mem_image.mpr ⟨x, mem_filter.mp hx⟩
  intro eq m hm
  have inj : Set.InjOn shortcut ↑s := card_image_iff.mp (congrArg card eq)
  have same := sum_image (f := fun x => probe x m) inj
  rw [eq] at same
  have t := totals m hm
  rw [same, Nat.add_comm] at t
  exact Nat.add_right_cancel t

theorem lap (h : Lap n p) : Identical (vertices n p) := by
  intro m hm
  rw [vertices, sum_image h.simple, sum_image h.simple]
  exact closed hm h.loop


theorem ternary_iff (odd : x % 2 = 1) (unit : ¬3 ∣ n) :
    hits 3 n (3*x) = 1 ↔ Mark x n := by
  have pos : 0 < x := by omega
  rw [hits_spec (by decide) (by positivity)]
  constructor
  · rintro ⟨i, hi⟩
    have lo := (Nat.le_div_iff_mul_le (by positivity : 0 < 3^i)).mp hi.ge
    have up := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3^i)).mp (Nat.lt_succ_of_le hi.le)
    have nz : i ≠ 0 := by
      intro e
      rw [e, pow_zero, Nat.div_one] at hi
      exact unit ⟨_,hi⟩
    have strict : 3*x*3^i < n := lt_of_le_of_ne lo fun e => unit ⟨x*3^i, by rw [← e, mul_assoc]⟩
    refine ⟨odd, i+1, by omega, ?_, ?_⟩
    · rwa [pow_succ, show 3^i * 3 * x = 3*x*3^i by ring]
    · rw [pow_succ', mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left (by rwa [Nat.mul_comm (3^i)]) (by decide)
  rintro ⟨_, r, hr, lo, up⟩
  obtain ⟨i, rfl⟩ : ∃ i, r = i+1 := ⟨r-1, by omega⟩
  rw [pow_succ', mul_assoc] at up
  rw [pow_succ, show 3^i * 3 * x = 3*x*3^i by ring] at lo
  exact ⟨i, le_antisymm (Nat.le_of_lt_succ
    ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (by
      rw [Nat.mul_comm]
      exact Nat.lt_of_mul_lt_mul_left up))) ((Nat.le_div_iff_mul_le (by positivity)).mpr lo.le)⟩

/-- This mark uses the odd input before the selected binary head. -/
def BinaryMark (x z : ℕ) : Prop :=
  z % 2 = 1 ∧ ∃ r ≥ 3, 2^r*x < z ∧ 3*z+1 < 2^r*(3*x+1)

theorem binary_iff (pos : 0 < x) (z : ℕ) :
    binary z (3*x) = 1 ↔ BinaryMark x z := by
  rw [binary, BinaryMark]
  rcases Nat.mod_two_eq_zero_or_one z with even | odd
  · simp [even]
  have step : 2*shortcut z = 3*z+1 := by simp [shortcut, odd]; omega
  rw [ite_eq_right (by omega : ¬z % 2 = 0), hits_spec (by decide) (by positivity)]
  constructor
  · rintro ⟨i, hi⟩
    have lo := (Nat.le_div_iff_mul_le (by positivity : 0 < 2^i)).mp hi.ge
    have up := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^i)).mp (Nat.lt_succ_of_le hi.le)
    have strict : 2^(i+1)*x < z := by
      rw [pow_succ, show 2^i*2*x = 2*(x*2^i) by ring]
      rw [show 3*x*2^i = 3*(x*2^i) by ring] at lo
      omega
    have high : 3*z+1 < 2^(i+1)*(3*x+1) := by
      rw [← step, pow_succ', mul_assoc, Nat.mul_comm (2^i)]
      exact Nat.mul_lt_mul_of_pos_left up (by decide)
    have enough : 3 ≤ i+1 := by
      by_contra! small
      have eq : i = 0 ∨ i = 1 := by omega
      rcases eq with rfl | rfl <;> norm_num at strict high <;> omega
    exact ⟨odd, _, enough, strict, high⟩
  rintro ⟨_, r, hr, lo, up⟩
  obtain ⟨i, rfl⟩ : ∃ i, r = i+1 := ⟨r-1, by omega⟩
  rw [← step, pow_succ', mul_assoc, Nat.mul_comm (2^i)] at up
  rw [pow_succ, show 2^i*2*x = 2*(x*2^i) by ring] at lo
  refine ⟨i, le_antisymm (Nat.le_of_lt_succ
    ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (Nat.lt_of_mul_lt_mul_left up)))
      ((Nat.le_div_iff_mul_le (by positivity)).mpr ?_)⟩
  rw [show 3*x*2^i = 3*(x*2^i) by ring]
  omega


private theorem count_ones (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℕ)
    (le : ∀ z ∈ s, f z ≤ 1) (iff : ∀ z ∈ s, f z = 1 ↔ P z) :
    (s.filter P).card = ∑ z ∈ s, f z := by
  calc
    _ = ∑ _z ∈ s.filter P, 1 := by simp
    _ = _ := by
      rw [sum_filter]
      refine sum_congr rfl fun z hz => ?_
      split
      · exact ((iff z hz).mpr (by assumption)).symm
      have := le z hz
      have : f z ≠ 1 := mt (iff z hz).mp (by assumption)
      omega

/-- The count equality holds separately for each odd source, even
when the source itself lies outside the lap. -/
theorem paired_marks (h : Lap n p) (odd : x % 2 = 1)
    [DecidablePred (Mark x)] [DecidablePred (BinaryMark x)] :
    ((vertices n p).filter (Mark x)).card =
    ((vertices n p).filter (BinaryMark x)).card := by
  have pos : 0 < x := by omega
  rw [count_ones _ _ (fun y => hits 3 y (3*x)) (fun _ _ => hits_le _ _ _)
      (fun _ hy => ternary_iff odd (h.unit_three hy)),
    count_ones _ _ (fun z => binary z (3*x)) _ (fun z _ => binary_iff pos z)]
  · exact (lap h _ (by positivity)).symm
  intro z _
  rw [binary]
  split
  · exact Nat.zero_le _
  exact hits_le _ _ _

end Prefixes
end ConjectureLab.Collatz
