module

public import ConjectureLab.CollatzMixingEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Two samples of small excess energy cover every residue

The last block of positions supplies the low digits. The earlier
one acquires a factor 3^d. A complete period of the squared
transform can be counted at most 3^d times. Cauchy-Schwarz
then bounds the contribution of all nonzero frequencies.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Mixing
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

open Positions Frontier

variable {S U : Sample} {d t n h : ℕ} {z : ℂ}

theorem repeated_sum (n : ℕ) (f : ℕ → ℝ) (u : ∀ i, 0 ≤ f i)
    (p : ∀ i, f (n+i)=f i) (q : 0<h) :
    ∑ j ∈ range n, f (h*j) ≤ (h:ℝ)*∑ i ∈ range n, f i := by
  have g (k : ℕ) : ∑ i ∈ range (k*n), f i = (k:ℝ)*∑ i ∈ range n, f i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [add_mul,one_mul,add_comm (k*n),sum_range_add]
      simp_rw [p]
      rw [ih]
      push_cast
      ring
  rw [← g,← sum_image (g := fun i => h*i)
    (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left q e)]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => u _)
  intro i hi
  obtain ⟨j,x,rfl⟩ := mem_image.mp hi
  exact mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp x) q)

theorem repeated_energy (f : First S) (e : Primitive n z) (p : 0<n) (q : 0<h) :
    energy S n (z^h) ≤ (h:ℝ)*energy S n z := by
  have u (i : ℕ) : transform S (z^(n+i)) = z^n * transform S (z^i) := by
    rw [transform,transform,mul_expect]
    apply expect_congr rfl
    intro j hj
    rw [pow_add z,mul_pow]
    have w : (z^n)^(S.value j)=(z^n)^1 :=
      pow_eq_pow_of_modEq (f j hj) (by rw [← pow_mul,e.order])
    rw [w,pow_one]
  unfold energy
  simp_rw [← pow_mul z h]
  exact repeated_sum n (fun i => ‖transform S (z^i)‖^2) (fun _ => sq_nonneg _)
    (by intro i; simp only [u,norm_mul,norm_pow,e.norm p,one_pow,one_mul]) q

theorem tail_norm (S : Sample) (n : ℕ) (z : ℂ) :
    (∑ i ∈ range n, ‖transform S (z^(i+1))‖^2)+1 = energy S (n+1) z := by
  rw [energy,sum_range_succ',pow_zero,transform_one,norm_one,one_pow]

theorem pair_bound (f : First S) (e : Primitive (n+1) z)
    (p : energy S (n+1) z ≤ 2)
    (q : energy U (n+1) (z^(2^t)) ≤ 1+1/3^(d+1)) :
    ∑ i ∈ range n, ‖transform (join S U t d) (z^(i+1))‖ < 1 := by
  simp_rw [join_transform,norm_mul,pow_right_comm z (_+1) (3^d),pow_right_comm z (_+1) (2^t)]
  have l := repeated_energy f e (by omega) (by positivity : 0 < (3:ℕ)^d)
  push_cast at l
  have a := tail_norm S n (z^(3^d))
  have b := tail_norm U n (z^(2^t))
  have g := l.trans (mul_le_mul_of_nonneg_left p (by positivity))
  have s := sum_mul_sq_le_sq_mul_sq (range n)
    (fun i => ‖transform S ((z^(3^d))^(i+1))‖)
    (fun i => ‖transform U ((z^(2^t))^(i+1))‖)
  have x := mul_le_mul (le_trans (le_add_of_nonneg_right zero_le_one) (a.le.trans g))
    (show (∑ i ∈ range n, ‖transform U ((z^(2^t))^(i+1))‖^2) ≤ 1/3^(d+1) by
      rw [← b] at q; linarith only [q])
    (sum_nonneg (fun i _ => sq_nonneg _)) (by positivity)
  have r : (3:ℝ)^d*2*(1/3^(d+1)) < 1 := by
    rw [pow_succ,mul_one_div,div_lt_one (by positivity)]
    exact mul_lt_mul_of_pos_left (by norm_num) (by positivity)
  have k := (s.trans x).trans_lt r
  exact lt_of_not_ge (fun h => k.not_ge (one_le_pow₀ h))

end
end Mixing
end ConjectureLab.Collatz
