module

public import ConjectureLab.CollatzLinearRouteSpacing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distinguishing two possible binary widths at a fixed scale
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearRoute

open Finset Route Real
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t l d r : ℕ} {a : Bool} {w v u : List Bool}
variable {e f : List ℤ} {z : ℝ}
variable {X Y : ℝ}

def visible (h : ℕ) (X : ℝ) := 1 < 2^(h+256)*|X|

theorem visible.pos (a : visible h X) : 0 < |X| := by
  by_contra! p
  exact a.not_ge ((mul_nonpos_of_nonneg_of_nonpos (by positivity) p).trans zero_le_one)

theorem log_side (a : visible h X) (b : visible h Y) :
    log |Y| - log |X| ≤ 2^(h+256)*|Y-X| := by
  rw [← log_div b.pos.ne' a.pos.ne']
  apply (log_le_sub_one_of_pos (div_pos b.pos a.pos)).trans
  rw [sub_le_iff_le_add,div_le_iff₀ a.pos]
  have d := mul_le_mul_of_nonneg_left a.le (abs_nonneg (Y-X))
  linarith only [d,abs_abs_sub_abs_le_abs_sub Y X,le_abs_self (|Y|-|X|)]

theorem log_distance (a : visible h X) (b : visible h Y) :
    |(log |Y|) - (log |X|)| ≤ 2^(h+256)*|Y-X| := by
  apply abs_sub_le_iff.mpr
  exact ⟨log_side a b,by rw [abs_sub_comm Y X]; exact log_side b a⟩

theorem log_shift (g : z ≠ 0) (a : 27^i*X=2^p*z) :
    log |X| = log |z| + shift p i := by
  have r := congrArg (fun v : ℝ => log |v|) a
  have u : X ≠ 0 := by intro e; rw [e,mul_zero] at a; exact mul_ne_zero (by positivity) g a.symm
  simp only [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 27^i),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^p)] at r
  rw [log_mul (by positivity) (abs_ne_zero.mpr u),log_mul (by positivity) (abs_ne_zero.mpr g),
    log_pow,log_pow] at r
  unfold shift
  linarith

set_option exponentiation.threshold 512 in
theorem same_scale (a : visible h X) (b : visible h Y) (hl : 4 ≤ h)
    (q : 2^(157*h)*|Y-X| ≤ 1) (g : z ≠ 0) (f : 27^i*X = 2^p*z) (c : 27^j*Y = 2^t*z)
    (hp : p ≤ 2^(h+8)) (ht : t ≤ 2^(h+8)) : i=j ∧ p=t := by
  have d := log_distance a b
  rw [log_shift g c,log_shift g f,add_sub_add_left_eq_sub] at d
  by_contra e
  have v := (shift_distinct (i:=i) (j:=j) hp ht (by omega)).trans
    (mul_le_mul_of_nonneg_left d (by positivity))
  rw [← mul_assoc,← pow_add] at v
  have r := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (by omega : 15*h+124+(h+256)+1 ≤ 157*h)) (abs_nonneg (Y-X))
  rw [pow_succ] at r
  linarith only [v,r,q]

end
end ConjectureLab.Collatz.LinearRoute
