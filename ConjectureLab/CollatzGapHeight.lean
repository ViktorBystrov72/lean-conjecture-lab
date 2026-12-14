module

public import ConjectureLab.CollatzGapBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sup norm and a negative power of the height
-/

@[expose] public section
namespace ConjectureLab.Collatz.SparseGap

open Sparse Filter Finset

noncomputable section

variable {k A t n : ℕ}

theorem height {v : Fin (k+1) → ℕ} (e : Box A n t v) :
    ‖integerPoint (v 0) (fun i => v i.succ)‖ ≤ ((2:ℝ)^n)^A := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  cases i using Fin.cases with
  | zero => simp [integerPoint]; exact_mod_cast (e.1 0).height
  | succ i => simp [integerPoint]; exact_mod_cast (e.1 i.succ).height

theorem nonzero {v : Fin (k+1) → ℕ} (e : Box A n t v) :
    integerPoint (v 0) (fun i => v i.succ) ≠ 0 := by
  intro w
  have a := congrFun w 0
  simp [integerPoint,(e.1 0).pos.ne'] at a

theorem inv_height {v : Fin (k+1) → ℕ} (e : Box A n t v) (p : 0 < A) :
    ((2:ℝ)^n)⁻¹ ≤ ‖integerPoint (v 0) (fun i => v i.succ)‖ ^ (-(A:ℝ)⁻¹) := by
  have z := norm_pos_iff.mpr (nonzero e)
  have h : (A:ℝ) ≠ 0 := by positivity
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) p.ne').mp
  rw [← Real.rpow_mul_natCast z.le,neg_mul,inv_mul_cancel₀ h,Real.rpow_neg_one,inv_pow]
  exact (inv_le_inv₀ (by positivity) z).mpr (height e)

end
end ConjectureLab.Collatz.SparseGap
