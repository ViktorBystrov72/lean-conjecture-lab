module

public import ConjectureLab.CollatzTransitionGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A narrow interval for a possible minimum

Suppose a transition violates the strict overlap required by
the limiting multipliers. The minimum m inside it differs by
at most 13 from a scaled right endpoint of the first word.
The estimate uses the number of odd inputs rather than the height
of an initial or final value.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Transitions
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally

variable {c v x m t a b e k h : ℕ}

theorem first_charge (high : ∀ l < k, m ≤ orbit shortcut l x)
    (low : x < 3^a*(c+1)) (eq : oddSteps k x+a=e) :
    (3*m+1-min k e)*2^k*orbit shortcut k x < (3*m+1)*(3^e*(c+1)) := by
  have ch := segment_charge high
  have p : oddSteps k x ≤ min k e := le_min (oddSteps_le k x) (by omega)
  by_cases small : min k e ≤ 3*m+1
  · have left := Nat.mul_le_mul_right (2^k*orbit shortcut k x)
      (by omega : 3*m+1-min k e+oddSteps k x ≤ 3*m+1)
    have right := Nat.mul_lt_mul_of_pos_left low
      (show 0 < (3*m+1)*3^oddSteps k x by positivity)
    rw [← eq] at left
    rw [← eq,pow_add]
    nlinarith only [left,right,ch]
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    rw [zero_mul,zero_mul]
    positivity

theorem start_near (high : ∀ l < k, m ≤ orbit shortcut l x)
    (low : x < 3^a*(c+1)) (eq : oddSteps k x+a=e)
    (atMin : orbit shortcut k x=m) (short : k ≤ 38) :
    m ≤ 3^e*(c+1)/2^k+13 := by
  have ch := first_charge high low eq
  rw [atMin] at ch
  have l : 3*m+1 ≤ 3*m+1-min k e+38 := by omega
  have h := Nat.mul_le_mul_right (2^k*m) l
  have g : m-13 ≤ 3^e*(c+1)/2^k := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    by_cases lt : m ≤ 13
    · simp [Nat.sub_eq_zero_of_le lt]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*m+1 by positivity)
    have f := congrArg (fun v => v*(3*m+1)*2^k) (Nat.sub_add_cancel (show 13 ≤ m by omega))
    nlinarith only [ch,h,f,Nat.zero_le (2^k*m),Nat.zero_le (2^k)]
  omega

theorem end_near (high : ∀ l < t, m ≤ orbit shortcut l m)
    (bound : 3^(e+oddSteps t m)*(c+1) ≤ 2^(k+t)*orbit shortcut t m)
    (large : 8192 ≤ m) (short : t ≤ 38) :
    3^e*(c+1) ≤ 2^k*(m+13) := by
  let d := oddSteps t m
  have le : d ≤ 38 := (oddSteps_le _ _).trans short
  let K := 3*m+1-d
  have p : 0 < K := by unfold K; omega
  have g : K+d=3*m+1 := by unfold K; omega
  have h : (3*m+1)*m ≤ K*(m+13) := by
    have := Nat.mul_le_mul_right m (show 3*m+1 ≤ K+38 by omega)
    nlinarith only [this,large,g,le]
  have ch := segment_charge high
  have z := congrArg (fun v => v*(2^t*orbit shortcut t m)) g
  have u : K*(2^t*orbit shortcut t m) ≤ (3*m+1)*(3^d*m) := by
    change (3*m+1)*_ ≤ (3*m+1)*(3^d*m)+d*_ at ch
    nlinarith only [ch,z]
  rw [pow_add,pow_add] at bound
  apply Nat.le_of_mul_le_mul_left _ (show 0 < K*3^d by positivity)
  have w := Nat.mul_le_mul_left K bound
  have left := Nat.mul_le_mul_left (2^k) u
  have right := Nat.mul_le_mul_left (2^k*3^d) h
  change K*(3^e*3^d*(c+1)) ≤ _ at w
  nlinarith only [w,left,right]

theorem band_index (ne : 3^e*(c+1) ≤ 2^k*(m+13)) (short : k ≤ 38) (small : m < 72000) :
    e < 35 := by
  have bound : 3^e ≤ 2^38*72012 := (Nat.le_mul_of_pos_right _ (Nat.succ_pos c)).trans
    (ne.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) short) (by omega)))
  by_contra! bad
  exact (by decide +kernel : ¬ (3:ℕ)^35 ≤ 2^38*72012)
    ((Nat.pow_le_pow_right (by decide) bad).trans bound)

end
end Transitions
end ConjectureLab.Collatz
