module

public import ConjectureLab.CollatzHistoryShort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Why the gap scan can discard the remaining competitors
-/

@[expose] public section
namespace ConjectureLab.Collatz.Histories

open Finset Filter Partners Frontier Savings Spectrum DyadicMin Increments InverseMass Periods Profiles
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

variable {fuel e g : ℕ} {next : ℕ → ℕ → ℕ → Bool}

theorem gaps_test (h : gapsOK fuel next k p q b = true) (j : ℕ) :
    p * 3^(k+1) ≤ 2^k * (2^j*b+2*p) ∨
      ((2^j*b+2*p)%3 = 0 → 3*p ≤ 2^j*b+2*p ∧
        next p (2^j*q) ((2^j*b+2*p)/3-p) = true) := by
  induction fuel generalizing q b j with
  | zero => simp [gapsOK] at h
  | succ fuel ih =>
    rw [gapsOK] at h
    split at h
    next a =>
      exact Or.inl (a.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos j)) _)))
    rw [Bool.and_eq_true] at h
    cases j with
    | zero =>
      right
      simp only [pow_zero,one_mul]
      intro m
      simpa only [ite_eq_left m,Bool.and_eq_true,decide_eq_true_eq] using h.1
    | succ j =>
      rw [pow_succ 2 j,mul_assoc _ _ b,mul_assoc _ _ q]
      exact ih h.2 j

theorem cut_down (l : d ≤ k) (h : p * 3^k ≤ 2^k * b) : p * 3^d ≤ 2^d * b := by
  induction k with
  | zero => rwa [show d=0 by omega]
  | succ k ih =>
    rcases eq_or_lt_of_le l with rfl|a
    · exact h
    apply ih (by omega)
    rw [pow_succ,pow_succ] at h
    linarith only [h,Nat.zero_le (p*3^k)]

theorem discard (a : Path t d x y) (c : Path s d u v)
    (l : d ≤ k) (r : p*v+p = q*y+m) (h : p*3^k ≤ 2^k*m) :
    2^s*(q*x) ≤ (p*2^t)*u := by
  apply skip_lower (k:=s) _ le_rfl c
  rw [Increments.skip,decide_eq_true_eq]
  have e := (shortcut_envelope t x).1
  rw [a.1,a.2] at e
  linarith only [Nat.mul_le_mul_left (2^d*q) e,
    Nat.mul_le_mul_left (2^t) (cut_down l h),
    congrArg (fun z => 2^t*2^d*z) r]

theorem split_difference (r : p*v = q*z+D) (a : 3*y+1 = 2^g*z)
    (c : 3*u+1 = 2^e*v) :
    ∃ m, 2^e*(2^g*D+q)+2*(2^g*p) = 3*m ∧
      (2^g*p)*u+2^g*p = (2^e*q)*y+m := by
  have f : 3*((2^g*p)*u+2^g*p) =
      3*((2^e*q)*y)+(2^e*(2^g*D+q)+2*(2^g*p)) := by
    linarith only [congrArg (fun i => 2^e*2^g*i) r,
      congrArg (fun i => 2^e*q*i) a,congrArg (fun i => 2^g*p*i) c]
  exact ⟨(2^g*p)*u+2^g*p-(2^e*q)*y,by omega,by omega⟩

end
end ConjectureLab.Collatz.Histories
