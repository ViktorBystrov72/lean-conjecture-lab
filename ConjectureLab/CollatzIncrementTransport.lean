module

public import ConjectureLab.CollatzIncrementMoving
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact transport of all residuals above one depth threshold
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open InverseMass Periods

theorem Follows.transport (h : Follows z b) (l : b < d) (i : ℕ) :
    (orbit shortcut i z:ℝ) - correction (d+oddSteps i z) (orbit shortcut i z) =
      gain i (oddSteps i z) * (z - correction d z) := by
  obtain ⟨x,a⟩ := opt_at (show 0 < d by omega) h.unit
  rw [correction_eq (h.extend l a i),correction_eq a,score_gain,score_gain,
    sub_sub_cancel,sub_sub_cancel,gain_add]
  ring

theorem Follows.residual_eq (h : Follows z b) (i : ℕ) :
    residual (orbit shortcut i z) = gain i (oddSteps i z) * residual z := by
  have r := (tendsto_add_atTop_iff_nat (oddSteps i z)).mpr
    (correction_limit (unit_orbit h.unit i))
  refine tendsto_nhds_unique (r.const_sub (orbit shortcut i z:ℝ)) ?_
  apply ((correction_limit h.unit).const_sub (z:ℝ) |>.const_mul (gain i (oddSteps i z))).congr'
  exact (eventually_gt_atTop b).mono fun d l => (h.transport l i).symm

theorem Follows.error_eq (h : Follows z b) (l : b < d) (i : ℕ) :
    correction (d+oddSteps i z) (orbit shortcut i z) - ceiling (orbit shortcut i z) =
      gain i (oddSteps i z) * (correction d z - ceiling z) := by
  have e := h.residual_eq i
  unfold residual at e
  linarith only [h.transport l i,e]

theorem Follows.error_bound (h : Follows z b) (l : b < d) (i : ℕ) :
    |relative z i (d+oddSteps i z) - share (orbit shortcut i z)| ≤
      |correction d z - ceiling z| := by
  have s := gain_bound (show Path i (oddSteps i z) z (orbit shortcut i z) from ⟨rfl,rfl⟩)
  have p : 1 ≤ (z:ℝ) := by have := h.unit; exact_mod_cast (by omega : 1 ≤ z)
  have q := unit_pos (unit_orbit h.unit i)
  rw [relative,share,← sub_div,h.error_eq l i,abs_div,abs_mul,abs_of_pos (gain_pos _ _),
    abs_of_pos q,div_le_iff₀ q,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (le_mul_of_one_le_right (gain_pos _ _).le p).trans s

end
end ConjectureLab.Collatz.Increments
