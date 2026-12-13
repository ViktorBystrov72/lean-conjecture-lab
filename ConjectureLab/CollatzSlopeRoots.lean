module

public import ConjectureLab.CollatzSlopeOffsets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A binomial recurrence for the square root of the offset

An even extension preserves both quantities. An odd extension
raises the count by one and its square root cost by at most the
charge for that extension.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace SlopeLaw
open Finset

noncomputable section

open InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

def roots (d t : ℕ) : ℝ := ∑ x ∈ starts d t, Real.sqrt (error t x)

theorem roots_zero (t : ℕ) : roots 0 t = 0 := by
  apply sum_eq_zero
  intro x a
  rw [error_zero (mem_filter.mp a).2,Real.sqrt_zero]

theorem roots_initial (d : ℕ) : roots d 0 = 0 := by
  apply sum_eq_zero
  intro x _
  simp [error,Partners.height,oddSteps,orbit]

theorem roots_nonneg (d t : ℕ) : 0 ≤ roots d t :=
  sum_nonneg fun _ _ => Real.sqrt_nonneg _

private def mark (d t x : ℕ) :=
  if oddSteps t x = d then Real.sqrt (error t x) else 0

private theorem pair (d : ℕ) (even : orbit shortcut t x % 2 = 0)
    (odd : orbit shortcut t z % 2 ≠ 0) (c : oddSteps t z = oddSteps t x)
    (h : error t z = error t x) :
    mark (d+1) (t+1) x + mark (d+1) (t+1) z ≤
      mark (d+1) t x + mark d t x + (if oddSteps t x = d then charge d t else 0) := by
  unfold mark
  rw [oddSteps_add t 1,oddSteps_add t 1,error_even even,c]
  simp only [oddSteps,even,ite_true,ite_eq_right odd,Nat.add_zero,Nat.zero_add,
    Nat.add_right_cancel_iff]
  by_cases e : oddSteps t x = d
  · rw [ite_eq_left e,ite_eq_left e,ite_eq_left e,add_assoc]
    exact add_le_add le_rfl (by simpa only [h,c,e] using root_step z t odd)
  · simp [e]

private theorem extend (d t x : ℕ) :
    mark (d+1) (t+1) x + mark (d+1) (t+1) (2^t+x) ≤
      mark (d+1) t x + mark d t x + (if oddSteps t x = d then charge d t else 0) := by
  have p : 3 ^ oddSteps t x % 2 = 1 := by rw [Nat.pow_mod]; simp
  have a := orbit_shortcut_affine t 1 x
  have h := error_lift t 1 x
  have c := oddSteps_affine t 1 x
  simp only [Nat.mul_one] at a h c
  by_cases e : orbit shortcut t x % 2 = 0
  · exact pair d e (by omega) c h
  rw [add_comm (mark _ _ x)]
  have r := pair d (by omega : orbit shortcut t (2^t+x) % 2 = 0) e c.symm h.symm
  simpa only [mark,c,h] using r

theorem roots_next (d t : ℕ) :
    roots (d+1) (t+1) ≤ roots (d+1) t + roots d t + t.choose d * charge d t := by
  have e := sum_le_sum (s := range (2^t)) fun x _ => extend d t x
  rw [sum_add_distrib,← sum_range_add,← Nat.mul_two,← pow_succ,
    sum_add_distrib,sum_add_distrib] at e
  unfold mark at e
  simp only [← sum_filter,sum_const,nsmul_eq_mul] at e
  rw [← starts_count]
  exact e

end
end SlopeLaw
end ConjectureLab.Collatz
