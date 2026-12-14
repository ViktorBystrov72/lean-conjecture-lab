module

public import ConjectureLab.CollatzOccupancyReciprocals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Summable logarithmic errors for cycles and simple segments

The cycles at a fixed floor must be disjoint. They may
appear again at another floor. For open paths we require
distinct inputs only through the penultimate vertex.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Occupancy

noncomputable section

open Finset Filter Descent Real

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M H : ℕ} {S : Finset ℕ}
variable {δ K : ℝ}

open Periods

theorem gap_sum {ι : Type*} {s : Finset ι} {n p : ι → ℕ}
    (laps : ∀ i ∈ s, Lap (n i) (p i))
    (sep : (↑s : Set ι).PairwiseDisjoint (fun i => vertices (n i) (p i)))
    (lo : ∀ i ∈ s, ∀ x ∈ vertices (n i) (p i), 2^k ≤ x) :
    scale k * ∑ i ∈ s, gap (p i) (oddSteps (p i) (n i)) ≤ envelope k := by
  refine (mul_le_mul_of_nonneg_left
    (sum_le_sum fun i hi => (laps i hi).bound) (scale_pos _).le).trans ?_
  rw [← sum_biUnion sep]
  apply Packed.reciprocals (track_packed periodic_track)
  · intro x hx
    obtain ⟨i,hi,mem⟩ := mem_biUnion.mp hx
    exact (laps i hi).sub mem
  intro x hx
  obtain ⟨i,hi,mem⟩ := mem_biUnion.mp hx
  exact lo i hi x mem

theorem gap_bound (c : Lap n t) (l : ∀ x ∈ vertices n t, 2^k ≤ x) :
    scale k * gap t (oddSteps t n) ≤ envelope k :=
  (mul_le_mul_of_nonneg_left c.bound (scale_pos k).le).trans
    (Packed.reciprocals (track_packed periodic_track) c.sub l)

theorem adjustment (h : Set.InjOn (fun i => orbit shortcut i n) ↑(range t))
    (l : ∀ i < t, 2^k ≤ orbit shortcut i n) :
    scale k * log (adjusted t n / ((n:ℝ)+1)) ≤ envelope k := by
  have e := adjusted_exp_bound t n
  rw [mul_comm] at e
  have b := (log_le_iff_le_exp (div_pos (adjusted_pos _ _) (by positivity))).mpr
    ((div_le_iff₀ (by positivity)).mpr e)
  refine (mul_le_mul_of_nonneg_left b (scale_pos k).le).trans ?_
  have r : ∑ i ∈ range t, 1/((orbit shortcut i n:ℝ)+1) =
      ∑ x ∈ vertices n t, 1/((x:ℝ)+1) := by rw [vertices,sum_image h]
  rw [r]
  apply Packed.reciprocals (states_packed n)
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨i,rfl⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact l i (mem_range.mp hi)


theorem gaps_summable {ι : Type*} {s : ℕ → Finset ι} {n p : ι → ℕ}
    (laps : ∀ k, ∀ i ∈ s k, Lap (n i) (p i))
    (sep : ∀ k, (↑(s k) : Set ι).PairwiseDisjoint (fun i => vertices (n i) (p i)))
    (lo : ∀ k, ∀ i ∈ s k, ∀ x ∈ vertices (n i) (p i), 2^k ≤ x) :
    Summable (fun k => scale k * ∑ i ∈ s k, gap (p i) (oddSteps (p i) (n i))) :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (scale_pos k).le
    (sum_nonneg fun i h => (laps k i h).positive.le))
    (fun k => gap_sum (laps k) (sep k) (lo k)) envelope_summable

theorem adjustments_summable {n t : ℕ → ℕ}
    (h : ∀ k, Set.InjOn (fun i => orbit shortcut i (n k)) ↑(range (t k)))
    (l : ∀ k, ∀ i < t k, 2^k ≤ orbit shortcut i (n k)) :
    Summable (fun k => scale k * log (adjusted (t k) (n k) / ((n k:ℝ)+1))) :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (scale_pos k).le
    (log_nonneg ((one_le_div (by positivity)).mpr (adjusted_lower _ _))))
    (fun k => adjustment (h k) (l k)) envelope_summable

end
end Occupancy
end ConjectureLab.Collatz
