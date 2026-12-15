module

public import ConjectureLab.CollatzTiltChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An exponential bound that pays for a union over at most W cubed rows
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

theorem polynomial {Y : ℝ} (h : 2^40 ≤ W) (a : 0 ≤ Y) (b : (W:ℝ) ≤ Y^2) :
    512*(W:ℝ)^3 ≤ exp Y := by
  have v : (2:ℝ)^40 ≤ W := by exact_mod_cast h
  have e : (W:ℝ)^4 ≤ (Y^2)^4 := pow_le_pow_left₀ (by positivity) b 4
  have d : (Y/8)^8 ≤ exp (Y/8)^8 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [add_one_le_exp (Y/8)]) _
  rw [← exp_nat_mul,show ((8:ℕ):ℝ)*(Y/8) = Y by push_cast; ring] at d
  linarith only [e,d,mul_le_mul_of_nonneg_right v (by positivity : 0 ≤ (W:ℝ)^3),
    pow_nonneg (Nat.cast_nonneg (α := ℝ) W) 3]

theorem exponential_small {Y : ℝ} (h : 2^40 ≤ W) (a : 0 ≤ Y) (b : (W:ℝ) ≤ Y^2) :
    512*(W:ℝ)^3 * exp (-Y) ≤ 1 := by
  rw [exp_neg,← div_eq_mul_inv]
  exact (div_le_one (exp_pos _)).mpr (polynomial h a b)

namespace Ready

variable {J U : ℕ} (h : Ready J U W)

theorem tail_small : 512*(W:ℝ)^3 * exp (-(W*h.bias.η)) ≤ 1 := by
  have a := h.bias.pos
  apply exponential_small h.wbig (by positivity)
  have b : (U:ℝ)^8 ≤ W := by
    exact_mod_cast (Nat.pow_le_pow_right h.upos (by decide : 8 ≤ 10)).trans h.width
  have e := congrArg (fun x : ℝ => x^2) h.eta_mul
  have l := mul_le_mul_of_nonneg_left b (sq_nonneg h.bias.η)
  have u : 1 ≤ (W:ℝ)*h.bias.η^2 := by linarith only [l,e]
  linarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg W)]

theorem counts_small (R P : Row) (o : Bool) :
    512*(W:ℝ)^3 *
      digits h.bias (duration J U W) R (deviates (duration J U W) (spread J W) o P) ≤ 1 := by
  refine le_trans (mul_le_mul_of_nonneg_left (count_tail h.bias R P _ _ o) (by positivity))
    (le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)) h.tail_small)
  linarith only [congrArg (fun x => x*h.bias.η) h.time_mul,h.window,
    mul_nonneg (Nat.cast_nonneg W) h.bias.pos.le]

end Ready

end
end ConjectureLab.Collatz.Tilt
