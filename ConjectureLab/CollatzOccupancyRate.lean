module

public import ConjectureLab.CollatzOccupancyGaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A rational lower bound for the critical rate

Apply the logarithmic tangent inequality with multiplicities
seven and twelve. The product of the corresponding bare step
factors is slightly larger than one.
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

theorem rate_margin : 19/10 < rate := by
  let a : ℝ := 1/2
  let b : ℝ := 3/2
  let u : ℝ := 7/10
  let v : ℝ := 6/5
  have pa : 0 < a := by norm_num [a]
  have pb : 0 < b := by norm_num [b]
  have pu : 0 < u := by norm_num [u]
  have pv : 0 < v := by norm_num [v]
  have x := log_le_sub_one_of_pos (by positivity : 0 < a^critical/u)
  have y := log_le_sub_one_of_pos (by positivity : 0 < b^critical/v)
  rw [log_div (by positivity) pu.ne',log_rpow pa] at x
  rw [log_div (by positivity) pv.ne',log_rpow pb] at y
  have e := log_pos (show 1 < a^7*b^12 by norm_num [a,b])
  have f := log_neg (show 0 < u^7*v^12 by positivity)
    (show u^7*v^12 < 1 by norm_num [u,v])
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at e f
  norm_num only [Nat.cast_ofNat] at e f
  have g := mul_pos critical_pos e
  change 19/10 < a^critical + b^critical
  simp only [u,v] at x y f
  linarith only [g,f,x,y]

theorem margin : 243/256 < damp := by rw [damp]; linarith only [rate_margin]

theorem margin_decay :
    Summable (fun k => scale k * OddMass.error k) := by
  let r : ℝ := (243/256)/damp
  have h : 0 < r := div_pos (by norm_num) damp_pos
  have l : r < 1 := (div_lt_one damp_pos).mpr margin
  have z : ‖r‖ < 1 := by rw [Real.norm_eq_abs,abs_of_pos h]; exact l
  have s := ((summable_pow_mul_geometric_of_norm_lt_one 1 z).add
    (summable_geometric_of_lt_one h.le l)).mul_left 1300
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (scale_pos k).le (OddMass.error_pos k).le) ?_ s
  intro k
  have e : weight k ≤ (k:ℝ)+1 := rpow_le_self_of_one_le
    (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by norm_num)
  have t := mul_le_mul_of_nonneg_right e (pow_nonneg h.le k)
  rw [scale,OddMass.error]
  simp only [pow_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ) ≤ 1300) |>.trans_eq
    (by rw [add_mul,one_mul]))
  rw [show r = (243/256)/damp from rfl,div_pow _ damp]
  exact le_of_eq (by ring)

end
end Occupancy
end ConjectureLab.Collatz
