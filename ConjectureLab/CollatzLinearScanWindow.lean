module

public import ConjectureLab.CollatzLinearScanRevolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A sampling window for a given log gap

In this window at least half the initial stock remains.
Even a large gap costs only a linear factor when comparing
the current payment with the loss over a full lap.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace LinearScan

noncomputable section

open Finset Filter Partners Periods CycleRows OddMass Real

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M H : ℕ} {S : Finset ℕ}
variable {δ K : ℝ}
variable {P m : ℕ}

def Window (P u d : ℕ) : Prop :=
  2*(d:ℝ)*gap P u ≤ u ∧ (u:ℝ) < 4*d*gap P u

theorem load_lower (h : Lap n P) (b : Window P (oddSteps P n) d) :
    3*(1-exp (-gap P (oddSteps P n))) ≤ 2*load n P d := by
  have x := h.positive
  have a := stock_lower h d
  have k := b.1
  have l : (oddSteps P n:ℝ)/2 ≤ stock n P d := by linarith only [a,k]
  have r : 0 ≤ 1-exp (-gap P (oddSteps P n)) := sub_nonneg.mpr
    (exp_le_one_iff.mpr (neg_nonpos.mpr x.le))
  have z := (mul_le_mul_of_nonneg_left l r).trans (lap_loss h d)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < oddSteps P n by exact_mod_cast h.odd_pos)
  linarith only [z]

theorem retention (h : Lap n P) (b : Window P (oddSteps P n) d) :
    3*gap P (oddSteps P n) ≤ (2*load n P d)*(1+gap P (oddSteps P n)) := by
  have g := h.positive
  have e := add_one_le_exp (gap P (oddSteps P n))
  have a := mul_le_mul_of_nonneg_left e (exp_pos (-gap P (oddSteps P n))).le
  rw [← exp_add,neg_add_cancel,exp_zero] at a
  have l := mul_le_mul_of_nonneg_right (load_lower h b) (show 0 ≤ 1+gap P (oddSteps P n)
    from by positivity)
  linarith only [a,l]

theorem Window.period (b : Window P (oddSteps P n) d) (h : Lap n P) :
    (P:ℝ) < 8*d*gap P (oddSteps P n) := by
  have a : (P:ℝ) ≤ 2*oddSteps P n := by exact_mod_cast time_bound h
  linarith only [a,b.2]

theorem Window.pos (b : Window P (oddSteps P n) d) (h : Lap n P) : 0 < d := by
  by_contra! e
  have l := b.period h
  rw [Nat.eq_zero_of_le_zero e,Nat.cast_zero,mul_zero,zero_mul] at l
  exact l.not_ge (Nat.cast_nonneg _)

end
end LinearScan
end ConjectureLab.Collatz
