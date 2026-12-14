module

public import ConjectureLab.CollatzDescentLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Recovering the free moment or a minimum

The mixed moment is at most half the free moment when the
terminal value is large compared with the minimum. On the
remaining paths the minimum pays for it.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}

theorem joint_start (h : s ≤ q) (p : factor q ≤ factor s) (n : ℕ) :
    1 ≤ joint q s n / factor q ^ n +
      (2^(q-s)-1) * ∑ k ∈ range n, cost q (factor q) (k+1) := by
  induction n with
  | zero => simp [joint_zero]
  | succ n ih =>
    rw [sum_range_succ,mul_add,← add_assoc,add_right_comm]
    linarith only [joint_lower h p n,ih]

theorem mix_split (p : 0 ≤ s) (h : s ≤ q) (v : 0 < L) (b : 2 ≤ L^(q-s))
    (a : 0 < m) (l : m ≤ w) :
    mix q s w m ≤ 1/2*w^q + L^s*m^q := by
  have g := a.trans_le l
  rcases le_total w (L*m) with u|u
  · apply le_add_of_nonneg_of_le (by positivity)
    have k := Real.rpow_le_rpow g.le u p
    rw [Real.mul_rpow v.le a.le] at k
    refine (mul_le_mul_of_nonneg_right k (Real.rpow_nonneg a.le (q-s))).trans_eq ?_
    rw [mul_assoc,← Real.rpow_add a,add_sub_cancel]
  have k := Real.rpow_le_rpow (by positivity) u (sub_nonneg.mpr h)
  rw [Real.mul_rpow v.le a.le] at k
  have f := (mul_le_mul_of_nonneg_right b (Real.rpow_nonneg a.le _)).trans k
  have e := mul_le_mul_of_nonneg_left f (Real.rpow_nonneg g.le s)
  rw [← Real.rpow_add g,add_sub_cancel] at e
  apply le_add_of_le_of_nonneg _ (by positivity)
  rw [mix]
  linarith only [e]

theorem joint_split (p : 0 ≤ s) (h : s ≤ q) (v : 0 < L) (b : 2 ≤ L^(q-s))
    (n : ℕ) :
    joint q s n / factor q ^ n ≤ 1/2 + L^s*cost q (factor q) n := by
  have g := factor_pos q
  rw [div_le_iff₀ (by positivity),cost,add_mul,mul_assoc,div_mul_cancel₀ _ (by positivity),
    ← free_total,mass,joint,total,total,total,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum (fun x _ => mix_split p h v b (low_pos n x) (low_le le_rfl))

theorem large_split (h : s < q) : ∃ L : ℝ, 0 < L ∧ 2 ≤ L^(q-s) := by
  refine ⟨(2:ℝ)^(q-s)⁻¹,by positivity,?_⟩
  rw [← Real.rpow_mul (by norm_num),inv_mul_cancel₀ (sub_pos.mpr h).ne',Real.rpow_one]

end
end Descent
end ConjectureLab.Collatz
