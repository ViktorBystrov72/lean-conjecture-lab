module

public import ConjectureLab.CollatzMismatchLocate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The chosen power of two contains every initial halving
-/

@[expose] public section
namespace ConjectureLab.Collatz.Mismatch

open Filter Finset LeadTrit Real Periods RecordSteps
open Palindrome (rank residue ones)

noncomputable section

variable {x y t d s i j k m n p q u v r w : ℕ}

theorem size_of_phase (a : 0 < x) (b : Markers.Near m q v)
    (f : log 3 ≤ phaseOf x + gap q v) : 3*m ≤ x := by
  have e : 3^(Nat.log 3 x+1)*3^v ≤ x*2^q := by
    have c : (3:ℝ)^(Nat.log 3 x+1)*3^v ≤ x*2^q := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity),
        log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
        log_pow,log_pow,log_pow,Nat.cast_add,Nat.cast_one]
      rw [phaseOf,gap] at f
      linarith only [f]
    exact_mod_cast c
  have d : x+1 ≤ 3^(Nat.log 3 x+1) := Nat.lt_pow_succ_log_self (by decide) _
  have g := Nat.mul_le_mul_left (3*m) ((Nat.mul_le_mul_right (3^v) d).trans e)
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 3^v)
  linarith only [g,Nat.mul_le_mul_left x b.2]

theorem Peak.large (f : Peak y p r) (h : Schedule n p u q v) (a : 0 < y) :
    3*(2*n+1) ≤ 2^r*y :=
  size_of_phase (by positivity) h.first.near (f.high a h.pair)

theorem Peak.lift (f : Peak y p r) (h : Schedule n p u q v) (a : 0 < y)
    (e : x=2^s*y) (l : x ≤ n) : s+3 ≤ r ∧ 2^r*y=2^(r-s)*x := by
  have b : s+2 < r := by
    by_contra! w
    have g := Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0 < 2) w)
    rw [pow_add,mul_right_comm,← e] at g
    have := f.large h a
    omega
  exact ⟨b,by rw [e,← mul_assoc,← pow_add,Nat.sub_add_cancel (by omega)]⟩

end
end ConjectureLab.Collatz.Mismatch
