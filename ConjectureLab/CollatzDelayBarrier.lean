module

public import ConjectureLab.CollatzDelayForecast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A crossing test with integer exponents
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Delays

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Fusion Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

/-- The strict inequality is tested using only the starting value
and the odd count up to the chosen shortcut time. -/
def Cross (s x : ℕ) : Prop :=
  2^(233*oddSteps s x)*x^147 < 2^(147*(s+13))

theorem high_step (h : 8192 ≤ x) :
    2^147 * (shortcut x)^147 ≤ 2^(233*oddSteps 1 x)*x^147 := by
  rw [← mul_pow]
  by_cases e : x%2=0
  · have q : 2*shortcut x=x := by rw [shortcut,ite_eq_left e]; omega
    simp [q,oddSteps,e]
  have q : 2*shortcut x=3*x+1 := by rw [shortcut,ite_eq_right e]; omega
  rw [q,show oddSteps 1 x=1 by simp [oddSteps,e],mul_one]
  have a := Nat.pow_le_pow_left (show (3*x+1)*8192 ≤ 24577*x by omega) 147
  rw [mul_pow,mul_pow] at a
  have v : 24577^147 ≤ 2^233*8192^147 := by decide +kernel
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 8192^147 by positivity)
  exact a.trans (by rw [mul_right_comm (2^233) (x^147)]; exact Nat.mul_le_mul_right _ v)

theorem high_path (h : ∀ i < s, 8192 ≤ orbit shortcut i x) :
    2^(147*s) * (orbit shortcut s x)^147 ≤ 2^(233*oddSteps s x)*x^147 := by
  induction s with
  | zero => simp [orbit,oddSteps]
  | succ j ih =>
    have a := ih (fun i l => h i (by omega))
    have b := high_step (h j (by omega))
    rw [shortcut_orbit_add,oddSteps_add,Nat.mul_succ,pow_add,Nat.mul_add 233,pow_add]
    change 2^(147*j)*2^147*(shortcut (orbit shortcut j x))^147 ≤ _
    rw [mul_assoc,mul_comm (2^(233*oddSteps j x)),mul_assoc]
    apply le_trans (Nat.mul_le_mul_left (2^(147*j)) b)
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ a

theorem Cross.low (c : Cross s x) : ∃ i ≤ s, orbit shortcut i x < 8192 := by
  by_contra! h
  have a := high_path (s:=s) (fun i l => h i l.le)
  apply Nat.not_le.mpr c
  rw [Nat.mul_add,pow_add,mul_comm 147 13,pow_mul 2 13,show 2^13=8192 by rfl]
  exact (Nat.mul_le_mul_left (2^(147*s)) (Nat.pow_le_pow_left (h s le_rfl) 147)).trans a

end
end Delays
end ConjectureLab.Collatz
