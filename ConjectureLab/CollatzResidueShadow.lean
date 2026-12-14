module

public import ConjectureLab.CollatzResidueOffsets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Certifying a zero charge by following the actual parities
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ResidueBounds

noncomputable section

open Finset Filter Partners Savings InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

/-- Numerator of the next auxiliary value with denominator doubled. -/
def raiseNum (x a b : ℕ) := if x%2=0 then a else 3*a+b

theorem shadow_step (p : 0 < b)
    (h : (raiseNum x a b : ℝ) / (2*b) ≤ offset t (shortcut x)) :
    (a:ℝ) / b ≤ offset (t+1) x := by
  rw [offset,pull]
  have q : (0:ℝ) < b := by exact_mod_cast p
  rw [div_le_iff₀ (by positivity)] at h
  rw [div_le_iff₀ q]
  unfold raiseNum at h
  split <;> rename_i s
  · rw [ite_eq_left s] at h
    linarith only [h]
  rw [ite_eq_right s] at h
  push_cast at h
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) q.le)
  linarith only [h]

theorem shadow_floor (h : a ≤ 2*b) (p : 0 < b) (t x : ℕ) :
    (a:ℝ) / b ≤ offset t x := by
  apply le_trans _ (offset_floor _ _)
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast h

/-- The auxiliary value and the actual start use the same branches. -/
def chase : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,a,b => decide (a ≤ 2*b)
  | t+1,x,a,b => if a ≤ 2*b then true else
      chase t (shortcut x) (raiseNum x a b) (2*b)

theorem chase_sound (h : chase t x a b = true) (p : 0 < b) :
    (a:ℝ) / b ≤ offset t x := by
  induction t generalizing x a b with
  | zero => exact shadow_floor (of_decide_eq_true h) p _ _
  | succ t ih =>
    rw [chase] at h
    split at h
    · exact shadow_floor (by assumption) p _ _
    apply shadow_step p
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using ih h (by positivity)

/-- Lift the two choices of the next binary digit in the *source*.
The value at the current time is x + m*q for 0 ≤ q < 2^k. -/
def inspect : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,t,x,_,a,b => chase t x a b
  | k+1,t,x,m,a,b => if a ≤ 2*b then true else
      inspect k t (shortcut x) (if x%2=0 then m else 3*m) (raiseNum x a b) (2*b) &&
      inspect k t (shortcut (x+m)) (if (x+m)%2=0 then m else 3*m)
        (raiseNum (x+m) a b) (2*b)

theorem inspect_step (h : (raiseNum x a b : ℝ) / ↑(2*b : ℕ) ≤
    offset t (shortcut x + (if x%2=0 then m else 3*m)*q)) (p : 0 < b) :
    (a:ℝ) / b ≤ offset (t+1) (x+m*(2*q)) := by
  apply shadow_step p
  rw [mul_left_comm]
  have e : (x+2*(m*q))%2 = x%2 := by omega
  have f : shortcut (x+2*(m*q)) = shortcut x+(if x%2=0 then m else 3*m)*q := by
    rw [shortcut,shortcut,e]
    split
    · omega
    rw [mul_assoc]; omega
  rw [f,raiseNum,e,← raiseNum]
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using h

theorem inspect_sound (h : inspect k t x m a b = true) (p : 0 < b) (l : q < 2^k) :
    (a:ℝ) / b ≤ offset (t+k) (x+m*q) := by
  induction k generalizing x m a b q with
  | zero =>
    have e : q = 0 := by rw [pow_zero] at l; omega
    simpa only [e,mul_zero,add_zero] using chase_sound (t:=t) (x:=x) (a:=a) h p
  | succ k ih =>
    rw [inspect] at h
    split at h
    · exact shadow_floor (by assumption) p _ _
    rw [Bool.and_eq_true] at h
    rw [pow_succ] at l
    have u : q/2 < 2^k := by omega
    rcases Nat.even_or_odd q with ⟨r,e⟩|⟨r,e⟩
    · rw [show q=2*(q/2) by omega]
      exact inspect_step (ih h.1 (by positivity) u) p
    rw [show x+m*q=x+m+m*(2*(q/2)) by
      conv => lhs; rw [show q=2*(q/2)+1 by omega, mul_add]
      ring]
    exact inspect_step (ih h.2 (by positivity) u) p

theorem no_fee (s : inspect k t 2 3 7 2 = true) (l : x < 2^(k+1)) :
    fee (t+k) x = 0 := by
  rw [pow_succ] at l
  rcases Nat.even_or_odd x with ⟨q,e⟩|⟨q,e⟩
  · rw [show x=2*q by omega,even_fee]
  have h := inspect_sound s (by decide) (show q<2^k by omega)
  rw [show x=2*q+1 by omega,odd_fee,add_comm (3*q) 2,charge]
  norm_num at h
  exact max_eq_left (by linarith only [h])

end
end ResidueBounds
end ConjectureLab.Collatz
