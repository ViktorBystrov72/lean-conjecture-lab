module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential moments of adjacent windows

Tangent lines with slopes 4/3 and 2/3 give a linear penalty for
oscillation. The result applies to arbitrary periodic real sequences.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Adjacent

noncomputable section
open Finset Real

variable {n k : ℕ} {a b d t : ℝ} {u : ℕ → ℝ}

def cost : ℝ := 5/3 * log 2 - log 3

private theorem tangent (x : ℝ) {s : ℝ} (p : 0 < s) :
    s * (x - log s + 1) ≤ exp x := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (x - log s)) p.le
  rwa [exp_sub,exp_log p,mul_div_cancel₀ _ p.ne'] at h

private theorem ordered (x y : ℝ) :
    x + y + (x-y)/3 + 2 - 2*cost ≤ exp x + exp y := by
  have l := tangent x (by norm_num : (0:ℝ) < 4/3)
  have r := tangent y (by norm_num : (0:ℝ) < 2/3)
  have z : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
  rw [log_div (by norm_num) (by norm_num),z] at l
  rw [log_div (by norm_num) (by norm_num)] at r
  unfold cost
  linarith only [l,r]

theorem pair (x y : ℝ) :
    x + y + |y-x|/3 + 2 - 2*cost ≤ exp x + exp y := by
  rcases le_total x y with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [ordered y x]
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  linarith only [ordered x y]

private theorem rotate (s : Function.Periodic u n) (j : ℕ) :
    ∑ i ∈ range n, u (i+j) = ∑ i ∈ range n, u i := by
  have e : ∑ i ∈ range (n+j), u i = ∑ i ∈ range (j+n), u i := by rw [Nat.add_comm n j]
  rw [sum_range_add,sum_range_add] at e
  have f (i : ℕ) : u (i+n) = u i := s i
  simp only [Nat.add_comm n,f,Nat.add_comm j] at e
  rw [add_comm] at e
  exact (add_left_cancel e).symm

theorem oscillation (s : Function.Periodic u n)
    (h : ∑ i ∈ range n, exp (u i) ≤ n) :
    (∑ i ∈ range n, u i) + (∑ i ∈ range n, |u (i+1) - u i|)/6 ≤ n*cost := by
  have f : Function.Periodic (fun i => exp (u i)) n := fun i => congrArg exp (s i)
  have a := sum_le_sum (s:=range n) (fun i _ => pair (u i) (u (i+1)))
  have b := rotate f 1
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
    div_eq_mul_inv,← sum_mul,rotate s 1,b] at a
  linarith only [h,a]

def window (k : ℕ) (u : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range k, u (i+j)

theorem difference (k : ℕ) (u : ℕ → ℝ) (i : ℕ) :
    window k u (i+1) - window k u i = u (i+k) - u i := by
  have a := sum_range_succ' (fun j => u (i+j)) k
  rw [sum_range_succ] at a
  have e : (∑ j ∈ range k, u (i+(j+1))) = window k u (i+1) := by
    apply sum_congr rfl
    intro j _
    rw [show i+(j+1) = i+1+j by omega]
  rw [e] at a
  simp only [Nat.add_zero] at a
  unfold window at *
  linarith only [a]

theorem mass (s : Function.Periodic u n) (k : ℕ) :
    ∑ i ∈ range n, window k u i = k * ∑ i ∈ range n, u i := by
  unfold window
  rw [sum_comm]
  simp only [rotate s,sum_const,card_range,nsmul_eq_mul]

/-- A signed drift telescopes. The remaining absolute variation forces
an improvement over the arithmetic-geometric mean bound. -/
theorem score (s : Function.Periodic u n) (p : 0 ≤ t)
    (v : ∀ i, d * u i + b * (u (i+k) - u i) ≤ |u (i+k) - u i|)
    (h : ∑ i ∈ range n, exp (t * (window k u i - a)) ≤ n) :
    t * (((k:ℝ)+d/6) * (∑ i ∈ range n, u i) - n*a) ≤ n*cost := by
  let z := fun i => t * (window k u i - a)
  have f : Function.Periodic z n := by
    intro i
    have e : window k u (i+n) = window k u i := by
      apply sum_congr rfl
      intro j _
      rw [Nat.add_right_comm]
      exact s _
    simp only [z,e]
  have g (i : ℕ) : |z (i+1)-z i| = t * |u (i+k)-u i| := by
    unfold z
    rw [← mul_sub,sub_sub_sub_cancel_right,difference,abs_mul,abs_of_nonneg p]
  have c := oscillation f h
  simp only [g] at c
  unfold z at c
  simp only [← mul_sum,sum_sub_distrib,mass s,sum_const,card_range,nsmul_eq_mul] at c
  have e := sum_le_sum (s:=range n) (fun i _ => v i)
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,rotate s k] at e
  linarith only [c,mul_le_mul_of_nonneg_left e p]

end
end ConjectureLab.Collatz.Returns.Adjacent
