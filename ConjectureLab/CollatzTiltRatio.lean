module

public import ConjectureLab.CollatzTiltEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An exponential of the signed difference of the two counts
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

variable (θ : Bias)

def radix := 1+θ.η

theorem radix_gt : 1 < radix θ := by unfold radix; linarith [θ.pos]
theorem radix_pos : 0 < radix θ := (by norm_num : (0:ℝ)<1).trans (radix_gt θ)

def ratio (P : Duo) := (radix θ)^P.ref.1 / (radix θ)^P.row.1

theorem ratio_pos (P : Duo) : 0 < ratio θ P :=
  div_pos (pow_pos (radix_pos _) _) (pow_pos (radix_pos _) _)

theorem ratio_ge {P : Duo} (h : P.row.1 ≤ P.ref.1) : 1 ≤ ratio θ P :=
  (one_le_div (pow_pos (radix_pos θ) _)).mpr
    (pow_le_pow_right₀ (radix_gt θ).le h)

theorem ratio_le {P : Duo} (h : P.ref.1 ≤ P.row.1) : ratio θ P ≤ 1 :=
  (div_le_one (pow_pos (radix_pos θ) _)).mpr
    (pow_le_pow_right₀ (radix_gt θ).le h)

theorem ratio_one {P : Duo} (h : P.see.gap=0) : ratio θ P = 1 := by
  rw [gap_value] at h
  rw [ratio,show P.ref.1=P.row.1 by omega,div_self (pow_pos (radix_pos θ) _).ne']

variable {P : Duo}

theorem ratio_step (i : ℕ) :
    ratio θ (P.next i) =
      ratio θ P * ((radix θ)^parity P.ref i / (radix θ)^parity P.row i) := by
  unfold ratio
  rw [Duo.next,Duo.follow,branch_step,branch_step]
  simp only [pow_add,div_mul_div_comm]

theorem ratio_hold (h : ¬P.see.mixed) (i : ℕ) (l : i ≤ 1) :
    ratio θ (P.next i) = ratio θ P := by
  have e : parity P.row i = parity P.ref i := not_ne_iff.mp (mt (mixed_iff P i l).mpr h)
  rw [ratio_step,e,div_self (pow_pos (radix_pos θ) _).ne',mul_one]

theorem ratio_shift (h : P.see.mixed) (i : ℕ) (l : i ≤ 1) :
    ratio θ (P.next i) = if parity P.ref i=0 then ratio θ P / radix θ
      else ratio θ P * radix θ := by
  have := (mixed_iff P i l).mp h
  have := parity_le P.ref i
  have := parity_le P.row i
  rw [ratio_step]
  split
  · rw [show parity P.ref i=0 by omega,show parity P.row i=1 by omega,pow_one,pow_zero,
      ← mul_div_assoc,mul_one]
  rw [show parity P.ref i=1 by omega,show parity P.row i=0 by omega,pow_one,pow_zero,div_one]

theorem ratio_move (h : P.see.mixed) (f : ℝ → ℝ) :
    advance θ (fun Q => f (ratio θ Q)) P =
      (1+θ.η)/2*f (ratio θ P / radix θ) + (1-θ.η)/2*f (ratio θ P * radix θ) := by
  simp only [advance,mix,vote,ratio_shift θ h 0 (by decide),ratio_shift θ h 1 le_rfl]
  have := parity_sum P.ref
  split_ifs <;> first | omega | ring

theorem ratio_mean (h : P.see.mixed) :
    advance θ (ratio θ) P = (1-θ.η^2/2)*ratio θ P := by
  have e := ratio_move θ h (fun x => x)
  rw [e]
  have g := radix_pos θ
  unfold radix at *
  field_simp
  ring

end
end ConjectureLab.Collatz.Tilt
