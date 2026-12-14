module

public import ConjectureLab.CollatzSparseForms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Eliminate a rational dependence between the smaller terms

A hyperplane with nonzero first coefficient cannot meet points
whose other coordinates are sufficiently small relative to the first.
A zero first coefficient allows a substitution in the original form.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Sparse

noncomputable section

open Filter Finset

variable {k d t x u y s h D B m n p N : ℕ}

def Terms (D X : ℕ) (v : Fin k → ℕ) : Prop :=
  ∀ i, Smooth (v i) ∧ D*v i ≤ X

theorem Terms.small {X : ℕ} {v : Fin k → ℕ} (t : Terms D X v) (pd : 0 < D) :
    ∀ i, Smooth (v i) ∧ v i ≤ X :=
  fun i => ⟨(t i).1,(Nat.le_mul_of_pos_left _ pd).trans (t i).2⟩

theorem form_bound {X : ℕ} {v : Fin k → ℕ} (t : Terms D X v) (a : Fin k → ℚ) :
    (D:ℚ)*|form a v| ≤ (∑ i, |a i|) * X := by
  rw [form,Finset.sum_mul]
  apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg D)).trans
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_of_nonneg (a:=(v i:ℚ)) (by positivity),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (t i).2) (abs_nonneg _)

theorem off_hyperplane (a : Fin (k+1) → ℚ) (nz : a 0 ≠ 0) :
    ∀ᶠ D : ℕ in atTop, ∀ (X : ℕ) (v : Fin k → ℕ), 0 < X → Terms D X v →
      form a (point X v) ≠ 0 := by
  let b : Fin k → ℚ := fun i => a i.succ
  obtain ⟨m,hm⟩ := exists_nat_gt ((∑ i, |b i|) / |a 0|)
  filter_upwards [eventually_ge_atTop m] with D le
  have h := (div_lt_iff₀ (abs_pos.mpr nz)).mp (hm.trans_le (Nat.cast_le.mpr le))
  intro X v px t e
  rw [form_point] at e
  have w : form b v = -(a 0 * X) := eq_neg_of_add_eq_zero_right e
  have bound := form_bound t b
  rw [w,abs_neg,abs_mul,abs_of_nonneg (a:=(X:ℚ)) (by positivity),← mul_assoc] at bound
  exact (mul_lt_mul_of_pos_right h (by exact_mod_cast px : (0:ℚ) < X)).not_ge bound

def eliminate (c b : Fin (k+1) → ℚ) (j : Fin (k+1)) : Fin k → ℚ :=
  fun i => c (j.succAbove i) - c j / b j * b (j.succAbove i)

theorem substitute {v : Fin (k+1) → ℕ} {b : Fin (k+1) → ℚ}
    (e : form b v = 0) (j : Fin (k+1)) (nz : b j ≠ 0) (c : Fin (k+1) → ℚ) :
    form c v = form (eliminate c b j) (v ∘ j.succAbove) := by
  have id : form c v = form (fun i => c i - c j / b j * b i) v := by
    conv_lhs => rw [← sub_zero (form c v),← mul_zero (c j / b j),← e]
    simp only [form,Finset.mul_sum,← Finset.sum_sub_distrib,sub_mul,mul_assoc]
  rw [id,form,Fin.sum_univ_succAbove _ j]
  simp only [div_mul_cancel₀ _ nz,sub_self,zero_mul,zero_add,form,eliminate,Function.comp_apply]

theorem pivot (a : Fin (k+2) → ℚ) (nz : a ≠ 0) (e : a 0 = 0) :
    ∃ j : Fin (k+1), a j.succ ≠ 0 := by
  by_contra! bad
  exact nz (funext (Fin.cases e bad))

end
end Sparse
end ConjectureLab.Collatz
