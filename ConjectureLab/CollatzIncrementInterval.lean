module

public import ConjectureLab.CollatzIncrementExample
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exact finite plateau and a uniform bound thereafter
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

theorem plateau_end : maximum 38 = 1/27 := by
  have c := small.later (show 5 ≤ 38 by decide)
  have e := (c.test (by decide) (by decide) (k:=1) (y:=41)
    (by rw [grow_odd (by decide : 27%2=1)]; decide) (by decide)).mpr ⟨last27,last41⟩
  norm_num at e
  exact e

theorem passed : Cleared 39 29 := by
  intro x h p o
  by_cases b : x < 27
  · exact small.later (by decide : 5 ≤ 39) x b p o
  rw [show x = 27 by omega]
  exact lost27

theorem plateau27 : maximum d = 1/27 ↔ 5 ≤ d ∧ d ≤ 38 := by
  have a : maximum 5 ≤ 1/27 := by simpa using cleared_bound small (by decide)
  have b : maximum 39 ≤ 1/29 := by simpa using cleared_bound passed (by decide)
  constructor
  · intro e
    constructor
    · by_contra! h
      have f := early.trans (maximum_steps (show d ≤ 4 by omega))
      rw [e] at f
      norm_num at f
    by_contra! h
    have f := (maximum_steps (show 39 ≤ d by omega)).trans b
    rw [e] at f
    norm_num at f
  rintro ⟨u,v⟩
  exact le_antisymm ((maximum_steps u).trans a) (plateau_end.symm.trans_le (maximum_steps v))

theorem arrival_drop (a : 1 < x) (o : ¬2 ∣ x)
    (e : orbit shortcut t x = 1) : Drop (oddSteps t x) x := by
  have p : 0 < x := by omega
  have g := restore t x
  rw [e,mul_one] at g
  have c := power_attains g
  have r := (reachesOne_iff_shortcut x).mpr ⟨_,e⟩
  by_contra h
  have b := c.bottom
  have f := le_antisymm (left_self _ _) (not_lt.mp h)
  change low (oddSteps t x) x = 2^(3*oddSteps t x)*x at f
  rw [f,bottom_scale] at b
  exact a.ne' (odd_bottom o b r)

theorem range_bound (l : 9168 ≤ d) : maximum d ≤ 1/3145729 := by
  have c : Cleared d 3145729 := by
    intro x h a o
    obtain ⟨t,k,e⟩ := Rounding.range_hit (x:=x) (by omega) (by omega)
    exact (arrival_drop a o e).later (by omega) ((oddSteps_le t x).trans (by omega))
  simpa using cleared_bound c (by decide)

end
end ConjectureLab.Collatz.Increments
