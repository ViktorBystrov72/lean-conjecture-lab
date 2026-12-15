module

public import ConjectureLab.CollatzTiltRound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tuning the bias and the potential to a prescribed reduction factor
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

namespace Ready

variable {J U : ℕ} (h : Ready J U W)

def bias : Bias where
  η := 1/(U:ℝ)^4
  pos := by have := h.upos; positivity
  small := one_div_le_one_div_of_le (by norm_num) (by
    exact_mod_cast (h.big.trans h.order).trans (Nat.le_self_pow (by decide : 4 ≠ 0) U))

def scale : Scale h.bias where
  L := J
  large := h.jpos
  rate := h.bias.η^2/(16*J)
  pos := by have := h.jpos; have := h.bias.pos; positivity
  budget := by
    have j : (0:ℝ) < J := by exact_mod_cast h.jpos
    rw [div_mul_eq_div_div,div_mul_cancel₀ _ j.ne']
    linarith only [sq_nonneg h.bias.η]

theorem eta_mul : h.bias.η * (U:ℝ)^4 = 1 := by
  have := h.upos
  exact one_div_mul_cancel (by positivity)

theorem time_mul : duration J U W * h.bias.η = (spread J W : ℝ) := by
  rw [duration,Nat.cast_mul,Nat.cast_pow,mul_assoc,mul_comm _ h.bias.η,h.eta_mul,mul_one]

theorem rate_mul : h.scale.rate*(16*J) = h.bias.η^2 := by
  have := h.jpos
  exact div_mul_cancel₀ _ (by positivity)

theorem ratio_cost : (duration J U W:ℝ) * (h.scale.rate / 8) =
    W * h.bias.η * J / 128 := by
  have e := h.rate_mul
  have d := h.time_mul
  rw [spread,Nat.cast_mul,Nat.cast_pow] at d
  have j : (0:ℝ) < J := by exact_mod_cast h.jpos
  apply (mul_left_cancel₀ j.ne')
  linarith only [congrArg (fun x => (duration J U W:ℝ)*x) e,
    congrArg (fun x => x*h.bias.η) d]

theorem window : W * h.bias.η ≤ spread J W * h.bias.η := by
  apply mul_le_mul_of_nonneg_right _ h.bias.pos.le
  exact_mod_cast (Nat.le_mul_of_pos_right W (by have := h.jpos; positivity : 0 < J^2))

end Ready

end
end ConjectureLab.Collatz.Tilt
