module

public import ConjectureLab.CollatzIntervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import ConjectureLab.CollatzPeriodCount

/-!
# A bound on the number of large cycle gaps

Cap each vertex charge at one. Doubling the cutoff changes the
total charge by an amount controlled by one interval count.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Periods
open Finset

open Intervals

theorem Track.dyadic {S : Set ℕ} (h : Track S) (k : ℕ) {s : Finset ℕ}
    (sub : ↑s ⊆ S) (hi : ∀ x ∈ s, x < 2^k) :
    (s.card : ℝ) ≤ 6 * rate^k := by
  let H := 11400*k
  have it : Set.InjOn (label H) ↑s := by
    intro x hx y hy eq
    exact (h.iterate H).2 (sub hx) (sub hy) (Prod.mk.inj eq).1
  have b := labelled (s := s) (B := 0) (k := k)
    (fun x hx => ⟨Nat.zero_le _, by simpa using hi x hx⟩) (H := H) (.inr le_rfl)
  rwa [card_image_of_injOn it] at b

private noncomputable def capped (k x : ℕ) : ℝ :=
  min 1 (2^k / ((x:ℝ)+1))

private theorem twice (k x : ℕ) :
    2 * capped k x ≤ capped (k+1) x + if x < 2^(k+1) then 1 else 0 := by
  have eq : (2:ℝ)^(k+1) / ((x:ℝ)+1) = 2 * (2^k / ((x:ℝ)+1)) := by
    rw [pow_succ', mul_div_assoc]
  unfold capped
  split
  · rename_i lt
    have le : (x:ℝ)+1 ≤ 2^(k+1) := by exact_mod_cast lt
    rw [min_eq_left ((one_le_div (by positivity)).mpr le)]
    linarith only [min_le_left (1:ℝ) (2^k / ((x:ℝ)+1))]
  · rename_i ge
    have le : (2:ℝ)^(k+1) ≤ x := by exact_mod_cast le_of_not_gt ge
    rw [min_eq_right (div_le_one_of_le₀ (by linarith : (2:ℝ)^(k+1) ≤ (x:ℝ)+1)
      (by positivity)), eq]
    linarith only [min_le_right (1:ℝ) (2^k / ((x:ℝ)+1))]

private theorem cap_bound {S : Set ℕ} (h : Track S) {s : Finset ℕ} (sub : ↑s ⊆ S)
    (j k : ℕ) (hi : ∀ x ∈ s, x < 2^(k+j)) :
    ∑ x ∈ s, capped k x ≤ 171 * rate^k := by
  induction j generalizing k with
  | zero =>
    have b := h.dyadic k sub hi
    calc
      _ ≤ ∑ _x ∈ s, (1:ℝ) := sum_le_sum fun _ _ => min_le_left _ _
      _ = (s.card:ℝ) := by simp
      _ ≤ _ := by linarith only [b, show 0 ≤ (s.card:ℝ) by positivity]
  | succ j ih =>
    let p := fun x => x < 2^(k+1)
    have upper := ih (k+1) (fun x hx => by
      rw [show k+1+j = k+(j+1) by omega]
      exact hi x hx)
    have low := h.dyadic (k+1) (s := s.filter p)
      (fun _ hx => sub (mem_filter.mp hx).1) (fun _ hx => (mem_filter.mp hx).2)
    have step : 2 * ∑ x ∈ s, capped k x ≤ ∑ x ∈ s, capped (k+1) x + ((s.filter p).card:ℝ) := by
      rw [mul_sum]
      apply (sum_le_sum (fun x (_ : x ∈ s) => twice k x)).trans_eq
      rw [sum_add_distrib, ← sum_filter]
      simp [p]
    have r := rate_pos
    have le : (171+6)*rate ≤ 2*171 := by norm_num [rate]
    rw [pow_succ rate] at upper low
    linarith only [upper, low, step,
      mul_le_mul_of_nonneg_right le (show 0 ≤ rate^k by positivity)]


private theorem Lap.cap {n p : ℕ} (c : Lap n p) (k : ℕ) :
    min 1 (2^k * gap p (oddSteps p n)) ≤ ∑ x ∈ vertices n p, capped k x := by
  by_cases hit : ∃ x ∈ vertices n p, (x:ℝ)+1 ≤ 2^k
  · obtain ⟨x, hx, small⟩ := hit
    have le := single_le_sum (f := capped k) (s := vertices n p)
      (fun y _ => show 0 ≤ capped k y by unfold capped; positivity) hx
    rw [capped, min_eq_left ((one_le_div (by positivity)).mpr small)] at le
    exact (min_le_left _ _).trans le
  push Not at hit
  apply (min_le_right _ _).trans
  apply (mul_le_mul_of_nonneg_left c.bound (by positivity : (0:ℝ) ≤ 2^k)).trans_eq
  rw [mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [capped, min_eq_right (div_le_one_of_le₀ (hit x hx).le (by positivity)), mul_one_div]

/-- A uniform bound, with multiplicity, for any finite family of disjoint laps. -/
theorem gap_budget {ι : Type*} {s : Finset ι} {n p : ι → ℕ}
    (laps : ∀ i ∈ s, Lap (n i) (p i))
    (sep : (↑s : Set ι).PairwiseDisjoint (fun i => vertices (n i) (p i))) (k : ℕ) :
    ∑ i ∈ s, min 1 (2^k * gap (p i) (oddSteps (p i) (n i))) ≤ 171 * rate^k := by
  let V := s.biUnion fun i => vertices (n i) (p i)
  have sub : ↑V ⊆ periodicPoints := by
    intro x hx
    obtain ⟨i, hi, mem⟩ := mem_biUnion.mp hx
    exact (laps i hi).sub mem
  apply (sum_le_sum (fun i hi => (laps i hi).cap k)).trans
  rw [← sum_biUnion sep]
  apply cap_bound periodic_track sub (V.sup id) k
  intro x hx
  have le : x ≤ V.sup id := le_sup (f := id) hx
  exact Nat.lt_of_le_of_lt (le.trans (Nat.le_add_left _ _)) Nat.lt_two_pow_self

theorem count_large_gaps {ι : Type*} {s : Finset ι} {n p : ι → ℕ}
    (laps : ∀ i ∈ s, Lap (n i) (p i))
    (sep : (↑s : Set ι).PairwiseDisjoint (fun i => vertices (n i) (p i)))
    (k : ℕ) (big : ∀ i ∈ s, 1 ≤ 2^k * gap (p i) (oddSteps (p i) (n i))) :
    (s.card:ℝ) ≤ 171 * rate^k := by
  apply le_trans _ (gap_budget laps sep k)
  rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun i hi => min_eq_left (big i hi))]
  simp

end Periods
end ConjectureLab.Collatz
