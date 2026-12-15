module

public import ConjectureLab.CollatzMismatchHit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cumulative cost of the recorded lengths and the exit phases
-/

@[expose] public section
namespace ConjectureLab.Collatz.Mismatch

open Filter Finset LeadTrit Real Periods RecordSteps
open Palindrome (rank residue ones)

noncomputable section

variable {x y t d s i j k m n p q u v r w : ℕ}

open ResidueBounds Rounding

def chargeAt (x i : ℕ) : ℝ := phaseOf (state x (i+1)) + residue (symbol x i)

theorem charge_pos (a : 0 < x) (i : ℕ) : 0 < chargeAt x i :=
  add_pos_of_nonneg_of_pos (phase_bounds (state_pos a _)).1
    (Palindrome.residue_bounds (symbol_pos a _)).1

theorem account (a : 0 < x) (n : ℕ) :
    ∑ i ∈ range n, chargeAt x i ≤ errorTerm (date x n) x := by
  induction n with
  | zero => rw [range_zero,sum_empty]; exact error_nonneg a _
  | succ n ih =>
    rw [sum_range_succ,date_step,error_step,chargeAt,next]
    exact add_le_add ih (jump a n).price.le

theorem costs (a : 0 < x) (n : ℕ) :
    ∑ i ∈ range n, residue (symbol x i) ≤ errorTerm (date x n) x := by
  apply le_trans _ (account a n)
  exact sum_le_sum fun i _ => le_add_of_nonneg_left (phase_bounds (state_pos a _)).1

theorem escape_bound (a : 0 < x) (f : InjectiveOrbit x) (n : ℕ) :
    ∑ i ∈ range n, chargeAt x i < 1/3 := by
  have g := high (t:=date x n) (fun i _ => miss_large a (Joint.escapes_miss a f) i)
    (Function.Injective.injOn f)
  linarith only [g,costAt_sum (vertices x (date x n)),account a n]

theorem total (a : 0 < x) (f : InjectiveOrbit x) :
    Summable (chargeAt x) ∧ Summable (fun i => residue (symbol x i)) ∧
      Summable (fun i => phaseOf (state x (i+1))) := by
  have g : Summable (chargeAt x) := summable_of_sum_range_le
    (fun i => (charge_pos a i).le) (fun i => (escape_bound a f i).le)
  exact ⟨g,Summable.of_nonneg_of_le (fun i => (Palindrome.residue_bounds (symbol_pos a i)).1.le)
    (fun i => le_add_of_nonneg_left (phase_bounds (state_pos a _)).1) g,
    Summable.of_nonneg_of_le (fun i => (phase_bounds (state_pos a _)).1)
      (fun i => le_add_of_nonneg_right (Palindrome.residue_bounds (symbol_pos a i)).1.le) g⟩

end
end ConjectureLab.Collatz.Mismatch
