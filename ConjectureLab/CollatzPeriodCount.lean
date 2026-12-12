module

public import ConjectureLab.CollatzPeriodClocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Counting large cycle gaps and sparsity of period lengths

Disjoint cycles with log gap at least 2^(-k) cost a unit each after
capping each vertex charge at one. The remaining cycles in an interval
have small errors in an irrational rotation, separated on good windows.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Periods
open Finset

private noncomputable def charge (k x : ℕ) : ℝ :=
  if x < 2^k then 1 else 2^k * (1 / ((x:ℝ)+1))

private theorem Lap.unit {n p : ℕ} (h : Lap n p) (k : ℕ)
    (big : 1 ≤ 2^k*gap p (oddSteps p n)) :
    1 ≤ ∑ x ∈ vertices n p, charge k x := by
  by_cases hit : ∃ x ∈ vertices n p, x < 2^k
  · obtain ⟨x, hx, lt⟩ := hit
    have le := single_le_sum (f := charge k) (s := vertices n p)
      (fun i _ => show 0 ≤ charge k i by unfold charge; split <;> positivity) hx
    rwa [charge, ite_eq_left lt] at le
  · push Not at hit
    have b := big.trans (mul_le_mul_of_nonneg_left h.bound (by positivity : 0 ≤ (2:ℝ)^k))
    rw [mul_sum] at b
    apply b.trans
    apply sum_le_sum
    intro x hx
    rw [charge, ite_eq_right (not_lt_of_ge (hit x hx))]

private theorem charges {s : Finset ℕ} (h : ↑s ⊆ periodicPoints) (k : ℕ) :
    ∑ x ∈ s, charge k x ≤ 271 * (97/50 : ℝ)^k := by
  let p := fun x => x < 2^k
  have low : ∑ x ∈ s.filter p, charge k x ≤ 4 * (97/50 : ℝ)^k := by
    have b := periodic_track.count k (s := s.filter p) (fun _ hx => h (mem_filter.mp hx).1)
      (fun _ hx => (mem_filter.mp hx).2)
    have e : (50:ℝ)^k*(s.filter p).card ≤ 4*97^k := by exact_mod_cast b
    calc
      _ = ∑ _x ∈ s.filter p, (1:ℝ) := sum_congr rfl fun _ hx =>
        ite_eq_left (mem_filter.mp hx).2
      _ = ((s.filter p).card : ℝ) := by simp
      _ ≤ _ := by
        rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
        exact e
  have high : ∑ x ∈ s.filter (fun x => ¬ p x), charge k x ≤ 267 * (97/50 : ℝ)^k := by
    have b := periodic_track.cost k (s := s.filter (fun x => ¬ p x))
      (fun _ hx => h (mem_filter.mp hx).1) (fun _ hx => le_of_not_gt (mem_filter.mp hx).2)
    calc
      _ = ∑ x ∈ s.filter (fun x => ¬ p x), 2^k * (1 / ((x:ℝ)+1)) :=
        sum_congr rfl fun _ hx => ite_eq_right (mem_filter.mp hx).2
      _ ≤ 2^k * (267 * (97/100 : ℝ)^k) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left b (by positivity)
      _ = _ := by rw [mul_left_comm, ← mul_pow]; norm_num
  rw [← sum_filter_add_sum_filter_not s p]
  linarith only [low, high]

/-- The number of disjoint cycles above the gap threshold counts cycles
with multiplicity even when several have the same length. -/
theorem large_gaps {ι : Type*} {s : Finset ι} {n p : ι → ℕ}
    (laps : ∀ i ∈ s, Lap (n i) (p i))
    (sep : (↑s : Set ι).PairwiseDisjoint (fun i => vertices (n i) (p i)))
    (k : ℕ) (big : ∀ i ∈ s, 1 ≤ 2^k*gap (p i) (oddSteps (p i) (n i))) :
    (s.card : ℝ) ≤ 271 * (97/50 : ℝ)^k := by
  calc
    _ = ∑ _i ∈ s, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ s, ∑ x ∈ vertices (n i) (p i), charge k x :=
      sum_le_sum fun i hi => (laps i hi).unit k (big i hi)
    _ ≤ _ := by
      rw [← sum_biUnion sep]
      apply charges
      intro x hx
      obtain ⟨i, hi, mem⟩ := mem_biUnion.mp hx
      exact (laps i hi).sub mem


theorem count_separated {s : Finset ℕ} {f : ℕ → ℝ} {R : ℝ} (pos : 0 ≤ R)
    (small : ∀ i ∈ s, |f i| ≤ R)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i < j → 1 ≤ |f j-f i|) :
    (s.card : ℝ) ≤ 2*R+1 := by
  let box := fun i => ⌊f i+R⌋₊
  have low (i : ℕ) (hi : i ∈ s) : (box i : ℝ) ≤ f i+R :=
    Nat.floor_le (by linarith [(abs_le.mp (small i hi)).1])
  have high (i : ℕ) : f i+R < box i + (1:ℝ) := Nat.lt_floor_add_one _
  have inside : Set.MapsTo box ↑s ↑(range (⌊2*R⌋₊+1)) := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (by
      linarith [(abs_le.mp (small i hi)).2])))
  have avoids (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) (lt : i < j) : box i ≠ box j := by
    intro same
    have a := low i hi
    have b := high i
    rw [same] at a b
    have close : |f j-f i| < 1 := by
      rw [abs_lt]
      constructor <;> linarith only [a, b, low j hj, high j]
    exact not_lt_of_ge (sep i hi j hj lt) close
  have inj : Set.InjOn box ↑s := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with lt | same | gt
    · exact (avoids i hi j hj lt eq).elim
    · exact same
    · exact (avoids j hj i hi gt eq.symm).elim
  have bound := card_le_card_of_injOn box inside inj
  rw [card_range] at bound
  have le : (s.card : ℝ) ≤ (⌊2*R⌋₊ : ℝ)+1 := by exact_mod_cast bound
  exact le.trans (add_le_add_left (Nat.floor_le (by positivity)) _)

private theorem small_errors {s : Finset ℕ} {A Q : ℕ} {α : ℝ} (w : Window α Q)
    (ha : 0 < α) (interval : ∀ i ∈ s, A ≤ i ∧ i < A+Q) (k : ℕ)
    (small : ∀ i ∈ s, ∃ u : ℕ, |i*α-u| ≤ 2 / 2^k) :
    (s.card : ℝ) ≤ 8*Q/2^k + 1 := by
  have all (i : ℕ) : ∃ u : ℕ, i ∈ s → |i*α-u| ≤ 2 / 2^k := by
    by_cases hi : i ∈ s
    · obtain ⟨u, b⟩ := small i hi
      exact ⟨u, fun _ => b⟩
    exact ⟨0, fun h => (hi h).elim⟩
  choose u hu using all
  let f := fun i : ℕ => 2*(Q:ℝ)*(i*α-u i)
  have bound (i : ℕ) (hi : i ∈ s) : |f i| ≤ 4*Q/2^k := by
    unfold f
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*(Q:ℝ))]
    exact (mul_le_mul_of_nonneg_left (hu i hi) (by positivity : 0 ≤ 2*(Q:ℝ))).trans_eq
      (by ring)
  have sep (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) (lt : i < j) : 1 ≤ |f j-f i| := by
    have near : j < i+Q := by have := interval i hi; have := interval j hj; omega
    unfold f
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*(Q:ℝ))]
    exact w.separates ha lt near _ _
  exact (count_separated (by positivity) bound sep).trans_eq (by ring)

/-- Discard all large gaps, retaining both integer clocks for each remaining reading. -/
theorem split_readings {a b Q A : ℕ} (s : Finset ℕ)
    (hits : ∀ i ∈ s, A ≤ i ∧ i < A+Q ∧ Reading a b i) (k : ℕ) :
    ∃ (t : Finset ℕ) (p u : ℕ → ℕ),
      (s.card : ℝ) ≤ 271 * (97/50 : ℝ)^k + t.card ∧
      ∀ i ∈ t, A ≤ i ∧ i < A+Q ∧ i = a*p i+b*u i ∧
        0 < gap (p i) (u i) ∧ 2^k * gap (p i) (u i) < 1 := by
  classical
  have all (i : ℕ) : ∃ n p, i ∈ s → Lap n p ∧ i = a*p+b*oddSteps p n := by
    by_cases hi : i ∈ s
    · obtain ⟨n, p, c⟩ := (hits i hi).2.2
      exact ⟨n, p, fun _ => c⟩
    exact ⟨0, 0, fun h => (hi h).elim⟩
  choose n p witness using all
  let big := fun i => 1 ≤ 2^k * gap (p i) (oddSteps (p i) (n i))
  have incl : ∀ i ∈ s.filter big, Lap (n i) (p i) :=
    fun i hi => (witness i (mem_filter.mp hi).1).1
  have sep : (↑(s.filter big) : Set ℕ).PairwiseDisjoint (fun i => vertices (n i) (p i)) := by
    intro i hi j hj ne
    apply (incl i hi).exclusive (a := a) (b := b) (incl j hj)
    rwa [← (witness i (mem_filter.mp hi).1).2, ← (witness j (mem_filter.mp hj).1).2]
  have heavy := large_gaps incl sep k (fun _ hi => (mem_filter.mp hi).2)
  let t := s.filter (fun i => ¬ big i)
  refine ⟨t, p, fun i => oddSteps (p i) (n i), ?_, ?_⟩
  · rw [← card_filter_add_card_filter_not (s := s) big, Nat.cast_add]
    exact add_le_add heavy le_rfl
  · intro i hi
    obtain ⟨mem, low⟩ := mem_filter.mp hi
    obtain ⟨lap, eq⟩ := witness i mem
    exact ⟨(hits i mem).1, (hits i mem).2.1, eq, lap.positive, lt_of_not_ge low⟩

theorem window_count {α : ℝ} {a b Q A : ℕ} (align : Aligned a b α)
    (w : Window α Q) (s : Finset ℕ)
    (hits : ∀ i ∈ s, A ≤ i ∧ i < A+Q ∧ Reading a b i) (k : ℕ) :
    (s.card : ℝ) ≤ 271 * (97/50 : ℝ)^k + 8*Q/2^k + 1 := by
  obtain ⟨t, p, u, heavy, ok⟩ := split_readings s hits k
  rw [add_assoc]
  apply heavy.trans
  apply add_le_add le_rfl
  apply small_errors (A := A) w align.1.1 _ k
  · intro i hi
    obtain ⟨_, _, eq, pos, low⟩ := ok i hi
    obtain ⟨m, bound⟩ := align.2 _ _ pos.le
    refine ⟨m, ?_⟩
    rw [eq]
    apply bound.trans
    rw [le_div_iff₀ (by positivity)]
    linarith only [low]
  · exact fun i hi => ⟨(ok i hi).1, (ok i hi).2.1⟩

end Periods
end ConjectureLab.Collatz
