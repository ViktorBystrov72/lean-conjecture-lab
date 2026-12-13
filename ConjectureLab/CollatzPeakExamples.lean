module

public import ConjectureLab.CollatzPeakDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Two exact peaks and an unbounded comparison on the known cycle

The winner at 4 comes from 3 after three steps. It loses to 1
at the next step. Starting at 1 wins the first visit to both
vertices against every possible source.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Peaks

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

open Midpoints Periods

variable {H : ℕ} {A : Finset ℕ}

theorem below_source (py : 0 < y) (hit : First y t x)
    (scale : (y:ℝ) ≤ slope t x * (x+1:ℕ))
    (small : ∀ z, 0 < z → z < x → ∀ i, orbit shortcut i z ≠ y) :
    Winner Set.univ y x t := by
  have low (z i : ℕ) (a : orbit shortcut i z = y) : x ≤ z :=
    le_of_not_gt fun l => small z (source_pos py a) l _ a
  refine ⟨⟨Set.mem_univ _,hit.1,?_⟩,fun _ _ _ e _ => low _ _ e⟩
  intro z i _ a
  rcases (low _ _ a).eq_or_lt with e|e
  · subst z
    exact first_max py hit a
  apply le_of_mul_le_mul_right _ (by exact_mod_cast source_pos py a : (0:ℝ)<z)
  exact (slope_bound a).trans (scale.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast e) (slope_pos _ _).le))

theorem first_two : Winner Set.univ 2 1 1 := by
  refine below_source (by decide) ⟨rfl,?_⟩ ?_ ?_
  · intro i l
    obtain rfl : i = 0 := by omega
    decide
  · norm_num [slope,gain,oddSteps]
  intro z p l
  omega

theorem first_four : Winner Set.univ 4 3 3 := by
  refine below_source (by decide) ⟨rfl,?_⟩ ?_ ?_
  · intro i l
    interval_cases i <;> decide
  · change (4:ℝ) ≤ gain 3 2 * (↑(3+1:ℕ):ℝ)
    norm_num [gain]
  intro z _ l i
  have f (w : ℕ) (a : w ≤ 2) (j : ℕ) : orbit shortcut j w ≤ 2 := by
    induction j generalizing w with
    | zero => exact a
    | succ j ih =>
      apply ih (shortcut w)
      interval_cases w <;> decide
  exact (show orbit shortcut i z < 4 from lt_of_le_of_lt (f z (by omega) i)
    (by decide)).ne

theorem change_at_four : Break Set.univ 4 := by
  rw [break_iff,show shortcut 4 = 2 by rfl,value_eq (by decide) (Set.mem_univ _) first_four.toPeak,
    value_eq (by decide) (Set.mem_univ _) first_two.toPeak]
  change gain 3 2 * gain 1 0 < gain 1 1
  norm_num [gain]

theorem first_one : Winner Set.univ 1 1 0 := first_two.root

theorem common_one : Common Set.univ 1 2 1 0 := by
  refine ⟨⟨mem_image.mpr ⟨0,by decide,rfl⟩,fun i l => by omega⟩,?_⟩
  intro k l
  interval_cases k
  · exact first_one.toPeak
  exact first_two.toPeak

end
end Peaks
end ConjectureLab.Collatz
