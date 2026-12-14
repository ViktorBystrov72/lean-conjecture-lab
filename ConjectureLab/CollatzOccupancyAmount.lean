module

public import ConjectureLab.CollatzOccupancyScan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The forward sum equals an exact truncation by target weight

The strict boundary on images corresponds to a strict
boundary on normalized inverse slopes. The source bound
is a consequence of the weight test.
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

open Partners

def amount (d k : ℕ) := ∑ x ∈ scan d (2^k), OddMass.weight d x

theorem amount_nonneg (d k : ℕ) : 0 ≤ amount d k := by
  exact sum_nonneg fun _ _ => OddMass.weight_nonneg d _

theorem scan_target (h : k ≤ d) :
    amount d k = ∑ y ∈ OddMass.large d (1/(2:ℝ)^k), InverseMass.best y d / (y:ℝ) := by
  classical
  rw [amount,scan_eq (by positivity) (Nat.pow_le_pow_right (by decide) h),
    Nat.cast_pow,Nat.cast_ofNat,OddMass.sources,sum_image]
  · exact sum_congr rfl fun _ m => (OddMass.source_chosen (mem_filter.mp m).1).weight_eq
  exact (OddMass.source_inj _).mono (filter_subset _ _)

theorem threshold_term (h : k ≤ d) :
    amount d k = ∑ x ∈ range (2^k),
      if 1/(2:ℝ)^k < OddMass.term d x then OddMass.term d x else 0 := by
  classical
  rw [amount,← sum_filter]
  have e : scan d (2^k) =
      (range (2^k)).filter (fun x => 1/(2:ℝ)^k < OddMass.term d x) := by
    rw [scan_eq (by positivity) (Nat.pow_le_pow_right (by decide) h),Nat.cast_pow,Nat.cast_ofNat]
    ext x
    rw [mem_filter,mem_range]
    constructor
    · intro a
      obtain ⟨g,t⟩ := OddMass.mem_sources.mp a
      exact ⟨OddMass.sources_small le_rfl a,by rw [OddMass.term,ite_eq_left g]; exact t⟩
    rintro ⟨_,b⟩
    rw [OddMass.term] at b
    split at b
    · exact OddMass.mem_sources.mpr ⟨by assumption,b⟩
    exact ((by positivity : 0 ≤ 1/(2:ℝ)^k).not_gt b).elim
  rw [← e]
  refine sum_congr rfl (fun x a => ?_)
  rw [OddMass.term,ite_eq_left ((scan_iff.mp a).1.active
    ((mem_range.mp (mem_filter.mp a).1).trans_le (Nat.pow_le_pow_right (by decide) h)))]

theorem amount_le (h : k ≤ d) : amount d k ≤ partialRow d k := by
  rw [threshold_term h,partialRow]
  refine sum_le_sum fun x _ => ?_
  split
  · exact le_rfl
  exact OddMass.term_nonneg _ x

end
end Occupancy
end ConjectureLab.Collatz
