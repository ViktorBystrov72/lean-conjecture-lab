module

public import ConjectureLab.CollatzIncrementBarrierCheck
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The limit obtained by following a single permanent source
-/

@[expose] public section
namespace ConjectureLab.Collatz.Profiles

open Finset Filter Partners Frontier Savings Spectrum DyadicMin Increments InverseMass Periods
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

/-- Normalized correction at infinity of paths starting at x. -/
def mark (x : ℕ) : ℝ := 1 - x * survival x

theorem mark_pos (x : ℕ) : 0 < mark x := by
  have a := (survival_bounds x).2
  rw [le_div_iff₀ (by positivity)] at a
  unfold mark
  by_cases p : survival x = 0
  · simp [p]
  linarith only [a,lt_of_le_of_ne (survival_bounds x).1 (Ne.symm p)]

theorem mark_lt (p : 0 < x) (h : InjectiveOrbit x) : mark x < 1 :=
  sub_lt_self _ (mul_pos (by positivity) ((survival_positive_iff p).mpr h))

/-- Every forward path from an odd bottom is optimal, even at even endpoints. -/
theorem forward (o : ¬2 ∣ x) (b : Bottom x) (q : Path t d x y) : Optimal d t x y := by
  refine ⟨o,q,?_⟩
  intro s z r
  by_contra! l
  apply bottom_no_drop.mp b d
  exact (drop_iff (by omega : 0 < x)).mpr
    ⟨s,2^t*z,l,by rw [grow_scale,image_of_path r,image_of_path q,mul_left_comm]⟩

theorem score_height (p : 0 < x) (t : ℕ) :
    score (oddSteps t x) t x (orbit shortcut t x) / orbit shortcut t x =
      1 - (x:ℝ) * (height t x)⁻¹ := by
  have f := shortcut_positive p t
  rw [score,height]
  field_simp

theorem score_limit (p : 0 < x) :
    Tendsto (fun t => score (oddSteps t x) t x (orbit shortcut t x) / orbit shortcut t x)
      atTop (nhds (mark x)) := by
  exact (((OddMass.height_limit p).const_mul (x:ℝ)).const_sub 1).congr'
    (Eventually.of_forall fun t => (score_height p t).symm)

theorem forward_limit (o : ¬2 ∣ x) (b : Bottom x) :
    Tendsto (fun t => relative x t (oddSteps t x)) atTop (nhds (mark x)) := by
  apply (score_limit (show 0 < x by omega)).congr'
  exact Eventually.of_forall fun t => (congrArg (fun r : ℝ => r / orbit shortcut t x)
    (correction_eq (forward o b (show Path t (oddSteps t x) x (orbit shortcut t x)
      from ⟨rfl,rfl⟩)))).symm

theorem mark_eq (h : Optimal d t x y) :
    mark x = 1 - ((y:ℝ) - correction d y) * survival y := by
  rw [correction_eq h,score_gain,sub_sub_cancel,mark,← gain_balance h.path]
  ring

end
end ConjectureLab.Collatz.Profiles
