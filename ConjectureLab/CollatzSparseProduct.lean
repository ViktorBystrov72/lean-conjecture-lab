module

public import ConjectureLab.CollatzSparseNorms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The small product for a sparse affine numerator

Take the unchanged coordinates at infinity and at 3. Use the altered
first row at 2. The power of 3 multiplying the first coordinate
cancels in the 3-adic norm. The remaining product is at most x
divided by the binary power.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Sparse

noncomputable section

open Filter Finset

variable {k d t x u y s h D B m n p N : ℕ}

attribute [local instance] primeFact

def integerPoint (X : ℕ) (v : Fin k → ℕ) : Fin (k+1) → ℤ :=
  fun i => point X v i

def localMatrix (c : Fin k → ℚ) (p : Nat.Primes) :=
  changeRow (PadicAlgCl p.val) (if p = two then c else 0)

def factor (c : Fin k → ℚ) (w : Fin (k+1) → ℤ) (p : Nat.Primes) : ℝ :=
  ∏ i, ‖(localMatrix c p).mulVec (fun j => w j) i‖

def product (c : Fin k → ℚ) (w : Fin (k+1) → ℤ) : ℝ :=
  (∏ i, ‖(w i:ℂ)‖) * (∏ p : places, factor c w p.val)

theorem factor_point (c : Fin k → ℚ) (X : ℕ) (v : Fin k → ℕ) (p : Nat.Primes) :
    factor c (integerPoint X v) p =
      ‖(X:PadicAlgCl p.val) + (form (if p = two then c else 0) v : PadicAlgCl p.val)‖ *
        ∏ i, localNorm p (v i) := by
  rw [factor,Fin.prod_univ_succ]
  simp only [integerPoint,Int.cast_natCast,localMatrix,on_tail,on_head,point_succ,localNorm]

theorem product_point (c : Fin k → ℚ) (X : ℕ) (v : Fin k → ℕ)
    (sm : ∀ i, Smooth (v i)) :
    product c (integerPoint X v) =
      (X:ℝ) * localNorm three X *
        ‖(X:PadicAlgCl two.val) + (form c v : PadicAlgCl two.val)‖ := by
  have vanish : form (0 : Fin k → ℚ) v = 0 := by simp [form]
  have cancel : (∏ i, (v i:ℝ)) * (∏ i, localNorm two (v i)) *
      (∏ i, localNorm three (v i)) = 1 := by
    rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun i _ => (sm i).product)
  rw [product,prod_places (factor c (integerPoint X v)),factor_point,factor_point,
    Fin.prod_univ_succ]
  simp only [integerPoint,Int.cast_natCast,point_zero,point_succ,Complex.norm_natCast,
    ite_true,ite_eq_right (by decide : three ≠ two),vanish,Rat.cast_zero,add_zero]
  change (X:ℝ) * (∏ i, (v i:ℝ)) * (_ * (localNorm three X * _)) = _
  conv_rhs => rw [← mul_one (_ * _ * _),← cancel]
  ring

theorem product_le {c : Fin k → ℚ} {v : Fin k → ℕ}
    (sm : ∀ i, Smooth (v i)) (e : Divides c (3^u*x) t v) :
    product c (integerPoint (3^u*x) v) ≤ x / (2:ℝ)^t := by
  rw [product_point c _ v sm,div_eq_mul_inv]
  exact mul_le_mul (initial x u) e.local_bound (norm_nonneg _) (Nat.cast_nonneg _)

theorem height_eq {X : ℕ} {v : Fin k → ℕ} (hi : ∀ i, v i ≤ X) :
    ‖integerPoint X v‖ = (X:ℝ) := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (Nat.cast_nonneg X)).mpr ?_) ?_
  · intro i
    cases i using Fin.cases with
    | zero => simp [integerPoint]
    | succ i => simpa [integerPoint] using hi i
  · simpa [integerPoint] using norm_le_pi_norm (integerPoint X v) 0

end
end Sparse
end ConjectureLab.Collatz
