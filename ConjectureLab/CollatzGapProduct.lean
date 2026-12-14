module

public import ConjectureLab.CollatzGapHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The product inequality with one possibly nonsmooth coordinate
-/

@[expose] public section
namespace ConjectureLab.Collatz.SparseGap

open Sparse Filter Finset

noncomputable section

variable {k A t n : ℕ} {v : Fin (k+1) → ℕ} {c : Fin (k+1) → ℚ}

attribute [local instance] primeFact

def tail (c : Fin (k+1) → ℚ) : Fin k → ℚ :=
  fun i => (c 0)⁻¹ * c i.succ

theorem tail_eq (z : c 0 ≠ 0) (v : Fin (k+1) → ℕ) :
    (v 0:ℚ) + form (tail c) (fun i => v i.succ) = (c 0)⁻¹ * form c v := by
  conv_rhs => rw [form,Fin.sum_univ_succ,mul_add,← mul_assoc,inv_mul_cancel₀ z,one_mul,mul_sum]
  simp only [form,tail,mul_assoc]


def price (c : Fin (k+1) → ℚ) := ‖((↑((c 0)⁻¹) : PadicAlgCl two.val))‖

theorem price_bound (c : Fin (k+1) → ℚ) :
    ∀ᶠ n : ℕ in atTop, price c ≤ (2:ℝ)^n := by
  obtain ⟨m,l⟩ := exists_nat_gt (price c)
  filter_upwards [eventually_ge_atTop m] with n e
  exact l.le.trans (by exact_mod_cast e.trans (Nat.lt_two_pow_self (n:=n)).le)

theorem padic_bound (z : c 0 ≠ 0) (h : High t (form c v)) :
    ‖(v 0 : PadicAlgCl two.val) + (form (tail c) (fun i => v i.succ) : PadicAlgCl two.val)‖
      ≤ price c * ((2:ℝ)^t)⁻¹ := by
  obtain ⟨w,e⟩ := h
  have f := tail_eq z v
  rw [e] at f
  have g := congrArg (Rat.castHom (PadicAlgCl two.val)) f
  simp only [map_add,map_natCast,map_mul,map_pow,map_ofNat,map_intCast,eq_ratCast] at g
  have u : ‖(2:PadicAlgCl two.val)‖ = (2:ℝ)⁻¹ := by
    have j : localNorm two 2 = (2:ℝ)⁻¹ := by simpa [two] using local_self two
    rw [localNorm,Nat.cast_ofNat] at j
    exact j
  rw [g,norm_mul,norm_mul,norm_pow,u,inv_pow,price]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (by positivity) (local_int two w)) (norm_nonneg _)

theorem product_small (e : Box A n t v) (z : c 0 ≠ 0) (h : High t (form c v))
    (l : price c ≤ 2^n) :
    Sparse.product (tail c) (integerPoint (v 0) (fun i => v i.succ)) ≤ ((2:ℝ)^n)⁻¹ := by
  rw [product_point _ _ _ (fun i => e.2 _ (Fin.succ_ne_zero i))]
  obtain ⟨u,b,f,_,g⟩ := (e.1 0).parts
  have a : (v 0:ℝ)*localNorm three (v 0) ≤ b := by rw [f]; exact initial _ _
  refine (mul_le_mul a (padic_bound z h) (norm_nonneg _) (Nat.cast_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right l (by positivity : (0:ℝ) ≤ ((2:ℝ)^t)⁻¹))
    (Nat.cast_nonneg b)).trans ?_
  rw [← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (by positivity),inv_mul_eq_div,
    le_div_iff₀ (by positivity),mul_assoc,← pow_two]
  exact_mod_cast g

end
end ConjectureLab.Collatz.SparseGap
