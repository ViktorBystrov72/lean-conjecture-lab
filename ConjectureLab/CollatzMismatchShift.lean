module

public import ConjectureLab.CollatzMismatchChoose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bisection on the original start accounts for its initial halvings
-/

@[expose] public section
namespace ConjectureLab.Collatz.Mismatch

open Filter Finset LeadTrit Real Periods RecordSteps
open Palindrome (rank residue ones)

noncomputable section

variable {x y t d s i j k m n p q u v r w : ℕ}

theorem phase_clear (h : Schedule n p u q v) (a : 0 < x) (l : x ≤ n) :
    phaseOf x+gap p u+gap q v < log 3 := by
  have c : x+1 ≤ 3^(Nat.log 3 x+1) := Nat.lt_pow_succ_log_self (by decide) _
  have e : (x:ℝ)+1 ≤ 3^(Nat.log 3 x+1) := by exact_mod_cast c
  have t := log_le_log (by positivity) e
  rw [log_pow,Nat.cast_add,Nat.cast_one] at t
  have g := one_sub_inv_le_log_of_pos (by positivity : (0:ℝ) < (x+1)/x)
  rw [inv_div,log_div (by positivity) (by positivity)] at g
  have f := mul_le_mul_of_nonneg_left g (by positivity : (0:ℝ) ≤ x+1)
  rw [mul_sub,mul_div_cancel₀ _ (by positivity)] at f
  have d := cheap h.first.near
  push_cast at d
  have r : (x:ℝ)+1+(x+1) ≤ 3*(2*n+1) := by
    linarith only [show (x:ℝ) ≤ n by exact_mod_cast l]
  rw [phaseOf]
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ x+1)
  linarith only [f,d,mul_le_mul_of_nonneg_right r h.pair.good.le,
    mul_lt_mul_of_pos_left h.pair.larger (by positivity : (0:ℝ)<x+1),
    mul_le_mul_of_nonneg_left t (by positivity : (0:ℝ)≤x+1)]

theorem Peak.unshift (f : Peak y p r) (h : Schedule n p u q v) (a : 0 < y)
    (e : x=2^s*y) (l : x ≤ n) : Peak x p (r-s) := by
  obtain ⟨_,d⟩ := f.lift h a e l
  refine ⟨by have := f.index; omega,fun i b => ?_⟩
  rw [← d,e,← mul_assoc,← pow_add]
  rcases lt_or_ge (i+s) p with c|c
  · exact f.best _ c
  let z := 2^(i+s-p)*y
  have g : z ≤ n := (Nat.mul_le_mul_right y
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : i+s-p ≤ s))).trans (e ▸ l)
  have t : 0 < z := by unfold z; positivity
  have u := phase_le t p
  rw [Palindrome.residue,record_rank h.pair.recd] at u
  change phaseOf (2^p*z) ≤ phaseOf z+gap p _ at u
  have w : 2^(i+s)*y=2^p*z := by
    unfold z
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le c]
  rw [w]
  linarith only [u,phase_clear h t g,f.high a h.pair]

theorem shift_eq (h : Schedule n p u q v) (a : 0 < y)
    (e : x=2^s*y) (l : x ≤ n) :
    chooseShift x p u q v+s=chooseShift y p u q v := by
  have f := chosen h.pair a
  have b : 0 < x := by rw [e]; positivity
  have g := Peak.unique b (chosen h.pair b) (f.unshift h a e l)
  have := (f.lift h a e l).1
  omega

end
end ConjectureLab.Collatz.Mismatch
