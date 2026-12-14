module

public import ConjectureLab.CollatzOccupancySurvey
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exact transfer of power bounds and the two sampling powers

The degree nineteen implication uses only local logarithm
estimates. The degree ten implication uses the explicit
irrationality-exponent assumption. Neither bound on the
readouts is established here.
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

def SurveyBound (b : ℕ) (q : ℝ) :=
  ∃ M : ℝ, ∀ᶠ j in atTop, ((↑((2:ℕ)^j):ℝ)^q) * readout b j ≤ M

theorem SurveyBound.weaken (a : SurveyBound b q) (h : r ≤ q) : SurveyBound b r := by
  obtain ⟨M,t⟩ := a
  refine ⟨M,t.mono fun j g => le_trans ?_ g⟩
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (Nat.two_pow_pos j : 1 ≤ 2^j)) h) (amount_nonneg _ _)

theorem survey_equiv (p : 0 < b) (h : q ≤ savingOrder b) :
    SurveyBound b q ↔ CurveBounds.PowerBound q := by
  constructor
  · rintro ⟨M,e⟩
    refine ⟨M+1,?_⟩
    filter_upwards [e,(weighted_errors p h).tendsto_atTop_zero.eventually
      (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with j a l
    unfold CurveBounds.scaledRow
    rw [differenceAt,mul_sub] at l
    linarith only [a,l]
  rintro ⟨M,e⟩
  refine ⟨M,?_⟩
  filter_upwards [e,clock_ready b] with j g l
  exact (mul_le_mul_of_nonneg_left (scan_lower l) (by positivity)).trans g

theorem survey_transfer (p : 0 < b) (m : r < savingOrder b) (h : r < q)
    (a : SurveyBound b q) :
    ∃ s, r < s ∧ CurveBounds.PowerBound s := by
  exact ⟨min q (savingOrder b),lt_min h m,
    (survey_equiv p (min_le_right _ _)).mp (a.weaken (min_le_left _ _))⟩

theorem degree_ten (u : CurveBounds.Sharp) (h : 1/2 < q) (a : SurveyBound 10 q) :
    NoEscape ∧ ∃ k, CurveBounds.BoundedDepth k ∧ (CollatzConjecture ↔ CycleRows.FiniteTest k) := by
  have m : 1/2 < savingOrder 10 := by
    rw [savingOrder]
    push_cast
    linarith only [exponent_lt]
  obtain ⟨_,l,g⟩ := survey_transfer (by decide) m h a
  exact u.reduction g l

theorem degree_nineteen (h : 15/16 < q) (a : SurveyBound 19 q) :
    NoEscape ∧ ∃ k, CycleRows.Test k ∧ (CollatzConjecture ↔ CycleRows.FiniteTest k) := by
  have m : 15/16 < savingOrder 19 := by
    rw [savingOrder]
    push_cast
    linarith only [exponent_lt]
  obtain ⟨_,l,g⟩ := survey_transfer (by decide) m h a
  have z := g.weaken l
  obtain ⟨k,t⟩ := CycleRows.test_of_rate (by
    unfold CurveBounds.Decays at z
    have r := z.pow 16
    rw [zero_pow (by decide : 16 ≠ 0)] at r
    apply r.congr
    intro j
    dsimp only [CurveBounds.scaledRow]
    rw [mul_pow,← rpow_mul_natCast (by positivity),
      show (15/16:ℝ)*((16:ℕ):ℝ) = ((15:ℕ):ℝ) by norm_num,rpow_natCast,mul_comm])
  exact ⟨CycleRows.test_repeats t,k,t,CycleRows.test_iff t⟩

end
end Occupancy
end ConjectureLab.Collatz
