module

public import ConjectureLab.CollatzDualReference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exactly one binary place is gained at the first discrepancy
-/

@[expose] public section
namespace ConjectureLab.Collatz.BinaryReadings

open Filter Finset LeadTrit Partners Real Periods
open Palindrome (rank residue ones ones_step ones_add ones_sum)

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c : ℕ}

open Mismatch

def index (x j : ℕ) := ones j x - Nat.log 3 x

theorem index_eq (f : Frame n p x w j k) :
    0 < index x j ∧ Nat.log 3 x+index x j = ones j x := by
  have := number f
  unfold index
  omega

theorem actual (f : Frame n p x w j k) :
    position x (index x j) = j+1 := by
  rw [← restored f.positive,(index_eq f).2]
  refine ⟨?_,?_⟩
  · have l := ones_step j x
    rw [f.change.2] at l
    omega
  rw [shortcut_orbit_add]
  exact no_adjacent (shortcut_positive f.positive j) f.change.2

theorem predicted (f : Frame n p x w j k) :
    baseline x w (index x j) = w+j := by
  have a := (compare_before f le_rfl (index x j)).not.mpr
    (show ¬position x (index x j)<j by rw [actual f]; omega)
  have b : baseline x w (index x j) < w+j+1 := by
    rw [baseline_lt x _ (by omega)]
    have l := prefix_rank f le_rfl
    have d := f.change.1
    unfold reference at d
    have := (index_eq f).2
    omega
  omega

theorem earlier (f : Frame n p x w j k) (a : d < index x j) :
    position x d < j ∧ baseline x w d = w+position x d := by
  have l := (position_lt f.positive j d).mpr (by have := (index_eq f).2; omega)
  exact ⟨l,before f l⟩

theorem first (f : Frame n p x w j k) :
    IsLeast {d | baseline x w d < w+position x d} (index x j) := by
  refine ⟨?_,fun d l => le_of_not_gt fun h => ?_⟩
  · change baseline x w (index x j) < w+position x (index x j)
    rw [predicted f,actual f]
    omega
  exact (earlier f h).2.not_lt l

end
end ConjectureLab.Collatz.BinaryReadings
