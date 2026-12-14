module

public import ConjectureLab.CollatzDescentMoments
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The cost of a new minimum

A mixed moment has a definite loss relative to the loss in
power of the minimum. The only possible new minimum lies
between one half of the old minimum and that minimum.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}

def mix (q s w m : ℝ) := w^s * m^(q-s)

def fee (q s : ℝ) := (1/2:ℝ)^s * ((q-s)/q)

theorem mix_same (p : 0 < w) (q s : ℝ) : mix q s w w = w^q := by
  rw [mix,← Real.rpow_add p,add_sub_cancel]

theorem mix_ge (p : 0 ≤ s) (h : 0 < m) (a : m ≤ w) :
    m^q ≤ mix q s w m :=
  (mix_same h q s).symm.trans_le (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow h.le a p) (by positivity))

theorem fee_pos (p : 0 ≤ s) (h : s < q) : 0 < fee q s :=
  mul_pos (by positivity) (div_pos (sub_pos.mpr h) (p.trans_lt h))

theorem fee_le (p : 0 ≤ s) (h : s < q) : fee q s ≤ 1 := by
  have b := p.trans_lt h
  refine (mul_le_of_le_one_left (div_nonneg (sub_nonneg.mpr h.le) b.le)
    (Real.rpow_le_one (by norm_num) (by norm_num) p)).trans ?_
  exact (div_le_one b).mpr (sub_le_self _ p)

theorem loss_ratio (p : 0 ≤ s) (h : s < q) (l : 1/2 ≤ r) (b : r ≤ 1) :
    fee q s * (1-r^q) ≤ r^s - r^q := by
  have a : 0 < r := by linarith
  have u := p.trans_lt h
  have k : 0 ≤ (q-s)/q := div_nonneg (sub_nonneg.mpr h.le) u.le
  have f := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ r^q-1 by linarith [Real.rpow_pos_of_pos a q]) k
    ((div_le_one u).mpr (sub_le_self _ p))
  rw [add_sub_cancel,← Real.rpow_mul a.le,mul_div_cancel₀ _ u.ne'] at f
  rw [fee,mul_assoc]
  refine (mul_le_mul (Real.rpow_le_rpow (by norm_num) l p)
    (show (q-s)/q*(1-r^q) ≤ 1-r^(q-s) by linarith only [f])
    (mul_nonneg k (sub_nonneg.mpr (Real.rpow_le_one a.le b u.le))) (by positivity)).trans_eq ?_
  rw [mul_sub,mul_one,← Real.rpow_add a,add_sub_cancel]

theorem loss_at_drop (p : 0 ≤ s) (h : s < q) (a : 0 < m)
    (l : m*(1/2) ≤ w) (b : w ≤ m) :
    mix q s w w - fee q s*w^q ≤ mix q s w m - fee q s*m^q := by
  have j : 0 < w := (by positivity : 0 < m*(1/2)).trans_le l
  have k := loss_ratio p h (show 1/2 ≤ w/m by rw [le_div_iff₀ a,mul_comm]; exact l)
    ((div_le_one a).mpr b)
  have eq (v : ℝ) : (w/m)^v * m^q = mix q v w m := by
    rw [Real.div_rpow j.le a.le,mix,Real.rpow_sub a,div_mul_eq_mul_div,← mul_div_assoc]
  have g := mul_le_mul_of_nonneg_right k (Real.rpow_nonneg a.le q)
  rw [mul_assoc,sub_mul,one_mul,sub_mul,eq,eq,show mix q q w m = w^q by simp [mix]] at g
  rw [mix_same j]
  linarith only [g]

end
end Descent
end ConjectureLab.Collatz
