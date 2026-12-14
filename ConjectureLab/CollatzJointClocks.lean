module

public import ConjectureLab.CollatzJointFamilies
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exact addition of the shortcut and ordinary periods
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Joint

noncomputable section

open Finset Filter Savings InverseMass Real ResidueBounds

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

open Periods

variable {ι : Type*} {I : Finset ι} {X P : ι → ℕ}

theorem clock_interval (p : 0 < x) (l : log x ≤ gap t d) (h : gap t d < log x + log 2) :
    x*3^d ≤ 2^t ∧ 2^t < 2*(x*3^d) := by
  unfold gap at l h
  have a : (x:ℝ)*3^d ≤ 2^t := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity)
      (by positivity),log_pow,log_pow]
    linarith only [l]
  have b : (2:ℝ)^t < 2*(x*3^d) := by
    rw [← log_lt_log_iff (by positivity) (by positivity),log_mul (by positivity)
      (by positivity),log_mul (by positivity) (by positivity),log_pow,log_pow]
    linarith only [h]
  exact_mod_cast And.intro a b

theorem clock_ceilings (p : 0 < x) (l : log x ≤ gap t d) (h : gap t d < log x + log 2) :
    Nat.clog 2 (x*3^d) = t ∧ Nat.clog 2 (x*6^d) = t+d := by
  obtain ⟨a,b⟩ := clock_interval p l h
  have e : x*6^d = (x*2^d)*3^d := by
    rw [show (6:ℕ)=2*3 by decide,mul_pow,← mul_assoc]
  refine ⟨slot_unique a b,?_⟩
  rw [e]
  apply slot_unique
  · rw [pow_add,mul_right_comm]
    exact Nat.mul_le_mul_right _ a
  rw [pow_add,mul_right_comm x,← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right b (by positivity)

theorem Family.window (f : Family I X P) :
    3^totalOdd I X P ≤ 2^(∑ i ∈ I, P i) ∧ 2^(∑ i ∈ I, P i) < 2*3^totalOdd I X P := by
  simpa only [one_mul] using clock_interval (by decide : 0 < 1)
    (by simpa only [Nat.cast_one,log_one] using f.nonneg)
    (by simpa only [Nat.cast_one,log_one,zero_add] using f.bound)

theorem Family.ceilings (f : Family I X P) :
    Nat.clog 2 (3^totalOdd I X P) = ∑ i ∈ I, P i ∧
    Nat.clog 2 (6^totalOdd I X P) = (∑ i ∈ I, P i) + totalOdd I X P := by
  simpa only [one_mul] using clock_ceilings (by decide : 0 < 1)
    (by simpa only [Nat.cast_one,log_one] using f.nonneg)
    (by simpa only [Nat.cast_one,log_one,zero_add] using f.bound)

theorem Family.sharp (f : Family I X P) (m : 1 ∉ allVertices I X P) :
    2^((∑ i ∈ I, P i)+1) < 3^(totalOdd I X P+1) := by
  have b := f.tight m
  unfold gap at b
  have a : (2:ℝ)^((∑ i ∈ I, P i)+1) < 3^(totalOdd I X P+1) := by
    rw [← log_lt_log_iff (by positivity) (by positivity),log_pow,log_pow]
    push_cast at b ⊢
    linarith only [b,log_margin]
  exact_mod_cast a

theorem Family.odd_clock (f : Family I X P) :
    Nat.log 3 (2^(∑ i ∈ I, P i)) = totalOdd I X P :=
  Nat.log_eq_of_pow_le_of_lt_pow f.window.1 (f.window.2.trans_le (by
    rw [pow_succ']; omega))

end
end Joint
end ConjectureLab.Collatz
