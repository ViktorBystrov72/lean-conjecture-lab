module

public import ConjectureLab.CollatzOccupancyLeaders
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Successive binary cutoffs in a harmonic row

Here the cutoff applies to the least fastest source.
The target still ranges over the whole first ternary block.
Each block reached by the common observation clock has
the same majorant as an injective orbit.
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

def partialRow (d k : ℕ) := ∑ x ∈ range (2^k), OddMass.term d x

theorem partialRow_mono (d : ℕ) (h : k ≤ j) : partialRow d k ≤ partialRow d j :=
  sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.pow_le_pow_right (by decide) h)) (fun _ _ _ => OddMass.term_nonneg _ _)

theorem partialRow_le (d k : ℕ) : partialRow d k ≤ OddMass.row d := by
  rw [OddMass.row_eq]
  exact (OddMass.term_sum d).sum_le_tsum _ fun _ _ => OddMass.term_nonneg _ _

theorem partialRow_step (l : long k d) :
    scale k * (partialRow d (k+1) - partialRow d k) ≤ majorant k := by
  classical
  let A := Ico (2^k) (2^(k+1))
  let s := A.filter (OddMass.Active d)
  have b : Inside (2^k) k s := by
    intro x h
    simpa only [pow_succ,mul_two] using mem_Ico.mp (mem_filter.mp h).1
  have e : partialRow d (k+1) - partialRow d k = ∑ x ∈ s, OddMass.term d x := by
    rw [partialRow,partialRow,← sum_Ico_eq_sub _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_succ k))]
    exact (sum_subset (filter_subset _ _) fun x h a => by
      rw [OddMass.term,ite_eq_right (fun g => a (mem_filter.mpr ⟨h,g⟩))]).symm
  rw [e]
  exact active_bound b l (fun x h => (mem_filter.mp h).2)

theorem partialRow_range (l : long j d) (h : k ≤ j) :
    scale k * (partialRow d j - partialRow d k) ≤ envelope k := by
  induction h using Nat.decreasingInduction with
  | self =>
    rw [sub_self,mul_zero]
    exact envelope_nonneg j
  | of_succ i lt ih =>
    have r : long i d := (Nat.mul_le_mul lt.le (Nat.add_le_add_right lt.le 3)).trans l
    rw [show partialRow d j - partialRow d i = (partialRow d (i+1) - partialRow d i) +
      (partialRow d j - partialRow d (i+1)) by ring,mul_add,envelope_step i]
    refine add_le_add (partialRow_step r) (le_trans ?_ (mul_le_mul_of_nonneg_left ih damp_pos.le))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (scale_step i) (sub_nonneg.mpr (partialRow_mono _ lt))

end
end Occupancy
end ConjectureLab.Collatz
