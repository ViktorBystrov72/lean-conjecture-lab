module

public import ConjectureLab.CollatzProfileEnds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform bound between each moving row and the profile
-/

@[expose] public section
namespace ConjectureLab.Collatz.Profiles

open Finset Filter Partners Frontier Savings Spectrum DyadicMin Increments InverseMass Periods
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

theorem mark_tail (p : 0 < n) (i : ℕ) :
    mark (orbit shortcut i n) ≤ profile n (-(oddSteps i n : ℤ)) :=
  (source_spec p _).maximal ⟨i,0,rfl,by simp [oddSteps]⟩

theorem portion_nonneg (d z : ℕ) : 0 ≤ portion d z := by
  by_cases u : 3 ∣ z
  · simp [portion,u]
  rw [portion_eq _ u]
  exact relative_nonneg (n:=z) (i:=0) u d

theorem gap_bound (p : 0 < n) (u : ¬3 ∣ orbit shortcut i n)
    (a : Optimal d t x (orbit shortcut i n)) (b : Bottom x) :
    profile n ((d:ℤ) - oddSteps i n) - portion d (orbit shortcut i n) ≤
      mark (orbit shortcut i n) := by
  have s : Source n ((d:ℤ) - oddSteps i n) x :=
    ⟨a.odd,b,i,t,a.path.1,by rw [a.path.2]; omega⟩
  have g := mul_nonneg (portion_nonneg d (orbit shortcut i n)) (mark_pos (orbit shortcut i n)).le
  rw [profile,(source_spec p _).unique s,mark_eq a,portion_eq _ u,mark]
  rw [portion_eq _ u,mark,div_mul_eq_mul_div,le_div_iff₀ (unit_pos u),zero_mul] at g
  rw [sub_le_comm,le_div_iff₀ (unit_pos u)]
  linarith only [g]

theorem row_bound (p : 0 < n) (k : ℕ) :
    ∀ᶠ i in atTop, ∀ d, oddSteps i n ≤ d+k →
      profile n ((d:ℤ) - oddSteps i n) - portion d (orbit shortcut i n) ≤
        profile n (-(oddSteps i n:ℤ)) := by
  obtain ⟨B,h⟩ := common_time p k
  filter_upwards [late_unit p,eventually_ge_atTop B,
    (odd_tends p).eventually (eventually_gt_atTop k)] with i u l r d q
  obtain ⟨x,a⟩ := opt_at (show 0 < d by omega) u
  exact (gap_bound p u a (h i l d _ x q a).1).trans (mark_tail p _)

end
end ConjectureLab.Collatz.Profiles
