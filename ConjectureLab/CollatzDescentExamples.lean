module

public import ConjectureLab.CollatzDescentCriterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A finite test of the unweighted count

Count the surviving offsets directly with natural numbers.
The interval starting at 32 and the interval starting at one
million give the same count at depth five.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M : ℕ} {S : Finset ℕ}

def pending (k z : ℕ) : Finset ℕ :=
  (range (2^k)).filter fun i => z+i ≤ valley k (z+i)

theorem pending_card (h : 2^k ≤ z) : ((pending k z).card : ℝ) = count k := by
  rw [← count_exact h,visits,window]
  have e (i : ℕ) : mark 1 (relative k (z+i)) =
      if z+i ≤ valley k (z+i) then (1:ℝ) else 0 := by
    have p : 0 < z+i := ((Nat.two_pow_pos _).trans_le h).trans_le (Nat.le_add_right _ _)
    simp only [mark,(mark_iff (k := k) p).trans stays_valley]
  simp only [e,← sum_filter]
  simp [pending]

theorem pending_five : pending 5 32 = {7,15,27,31} := by decide +kernel

theorem count_five : count 5 = 4 := by
  rw [← pending_card (by decide : 2^5 ≤ 32)]
  exact_mod_cast (by decide +kernel : (pending 5 32).card = 4)

theorem distant_five : (pending 5 1000000).card = 4 := by
  exact_mod_cast (pending_card (by decide : 2^5 ≤ 1000000)).trans count_five

theorem count_seven : count 7 = 13 := by
  rw [← pending_card (by decide : 2^7 ≤ 128)]
  exact_mod_cast (by decide +kernel : (pending 7 128).card = 13)

theorem one_delay : Stays 2 1 ∧ low 2 1 < 1 := by
  refine ⟨stays_valley.mpr (by decide),lt_of_le_of_lt (low_le (i := 2) le_rfl) ?_⟩
  norm_num [Peaks.slope,InverseMass.gain,oddSteps,shortcut]

end
end Descent
end ConjectureLab.Collatz
