module

public import ConjectureLab.CollatzQueryThreeTurns
import Mathlib.Tactic.Linarith

/-!
# Periodic signed counts

If the count at degree d has period h, then the time difference at
distance h in degree d+1 just follows the doubling orbit. Three such
differences sum to zero for the ternary digit test.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

open Frontier

variable {h k d n a : ℕ} {f : ℕ → ℤ}

def Repeats (f : ℕ → ℤ) (d h : ℕ) : Prop :=
  ∀ k y, tally f (k+h) d y = tally f k d y

theorem Repeats.advance (p : Repeats f d h) (k y : ℕ) :
    tally f (k+h) (d+1) y - tally f k (d+1) y = tally f h (d+1) (2^k*y) := by
  induction k generalizing y with
  | zero => rw [Nat.zero_add,tally_empty _ (zero_time d _),sub_zero,pow_zero,one_mul]
  | succ k ih =>
    rw [Nat.succ_add,tally_step,tally_step,p k,add_sub_add_right_eq_sub,ih,pow_succ,
      mul_assoc]

theorem wave_period (n a d : ℕ) : Repeats (wave n a) d (period (n+d)) := by
  induction d with
  | zero =>
    intro k y
    rw [tally_no_odds,tally_no_odds,pow_add,mul_assoc]
    exact wave_congr (by
      have e := ((power_returns n).mul_right y).mul_left (2^k)
      rwa [one_mul] at e) _
  | succ d ih =>
    intro k y
    let h := period (n+d)
    have e : period (n+d.succ) = h*3 := triple_period _
    have a₀ := ih.advance k y
    have a₁ := ih.advance (k+h) y
    have a₂ := ih.advance (k+h+h) y
    rw [pow_add 2 k h,mul_comm (2^k),mul_assoc] at a₁
    rw [Nat.add_assoc k h h,pow_add 2 k (h+h),mul_comm (2^k),mul_assoc] at a₂
    rw [e,show k+h*3=k+(h+h)+h by omega]
    change tally (wave n a) (k+(h+h)+h) (d+1) y = _
    change tally (wave n a) (k+h+h) (d+1) y - _ = _ at a₁
    rw [Nat.add_assoc k h h] at a₁
    linarith only [a₀,a₁,a₂,three_turns n a h d (2^k*y)]

end ConjectureLab.Collatz.Census
