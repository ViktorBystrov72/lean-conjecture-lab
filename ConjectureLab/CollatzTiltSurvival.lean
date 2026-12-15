module

public import ConjectureLab.CollatzTiltDiscount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common distribution leaves few rows distinct from the reference
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

namespace Ready

variable {J U : ℕ} {P : Row} {ξ : ℝ} (h : Ready J U W)

set_option exponentiation.threshold 512

theorem returns_paid : 32*U*((h.scale.rate+3*h.bias.η)*2^460) ≤ 1 := by
  have r : h.scale.rate ≤ h.bias.η := by
    linarith only [rate_le h.scale,bias_square h.bias,h.bias.pos]
  have g : (2:ℝ)^467 ≤ (U:ℝ)^3 := by
    exact_mod_cast le_trans (by decide : (2:ℕ)^467 ≤ 2^500)
      ((h.large.trans h.order).trans (Nat.le_self_pow (by decide) _))
  have u := Nat.cast_nonneg (α := ℝ) U
  linarith only [mul_le_mul_of_nonneg_left r u,
    mul_le_mul_of_nonneg_right g (mul_nonneg u h.bias.pos.le),h.eta_mul]

theorem survivors (g : Inside a W ξ P) (p : 0 ≤ ξ) :
    16*U * digits h.bias (duration J U W) (reference a W ξ)
      (risk (duration J U W) P (reference a W ξ)) ≤ 1 := by
  let Q : Duo := ⟨P,reference a W ξ⟩
  have l : Q.see.gap+duration J U W < 2^(J-2) :=
    (Nat.add_le_add_right g.gap.2.2 _).trans_lt h.room
  have b : J-2+2 ≤ h.scale.L := by
    change J-2+2 ≤ J
    have := h.big
    omega
  have d := biased_pair h.scale Q g.gap.1 (g.flux_le p) l b
  have e : mean h.bias (duration J U W) Q Duo.alive =
      digits h.bias (duration J U W) (reference a W ξ)
        (risk (duration J U W) P (reference a W ξ)) := by
    change digits h.bias (duration J U W) Q.ref
      (fun z => (Q.follow (duration J U W) z).alive) = _
    simp only [alive_eq]
    rfl
  rw [← e]
  have v := h.paid g
  unfold Q at *
  linarith only [mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α := ℝ) U),v,h.returns_paid]

end Ready

end
end ConjectureLab.Collatz.Tilt
