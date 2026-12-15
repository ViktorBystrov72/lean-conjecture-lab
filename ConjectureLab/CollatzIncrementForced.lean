module

public import ConjectureLab.CollatzIncrementDetours
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A forced final shortcut preserves optimal sources
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open InverseMass Periods

/-- Every optimal history at this depth into T(y) uses the edge from y. -/
def Forces (y D : ℕ) : Prop := ∀ ⦃x t⦄,
  Optimal D (t+1) x (shortcut y) → orbit shortcut t x = y

theorem last_count (p : Path (t+1) D x z) (e : orbit shortcut t x = y) :
    shortcut y = z ∧ oddSteps t x + oddSteps 1 y = D := by
  obtain ⟨a,b⟩ := p
  rw [shortcut_orbit_add t 1,e] at a
  rw [oddSteps_add t 1,e] at b
  exact ⟨a,b⟩

theorem Forces.preserve (f : Forces y (d + oddSteps 1 y)) (u : ¬3 ∣ y) (l : 0 < d)
    (a : Optimal d t x y) :
    Optimal (d + oddSteps 1 y) (t+1) x (shortcut y) := by
  obtain ⟨w,c⟩ := opt_at (show 0 < d+oddSteps 1 y by omega) (unit_orbit u 1)
  change Optimal _ (time _ (shortcut y)) w (shortcut y) at c
  generalize time (d+oddSteps 1 y) (shortcut y) = s at c
  have h := c.path.2.symm.trans_le (oddSteps_le _ _)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  have e := f c
  have b : Path i d w y := ⟨e,Nat.add_right_cancel (last_count c.path e).2⟩
  have q : Path 1 (oddSteps 1 y) y (shortcut y) := ⟨rfl,rfl⟩
  obtain ⟨rfl,rfl⟩ := a.unique (optimal_prefix c b q)
  exact c

theorem last_score (p : Path (t+1) D x z) (e : orbit shortcut t x = y)
    {c : ℝ} (h : 0 ≤ c) (b : score (oddSteps t x) t x y ≤ c*y) :
    score D (t+1) x z ≤ 1/2 + c*z := by
  obtain ⟨a,rfl⟩ := last_count p e
  have m : score (oddSteps 1 y) 1 y z ≤ 1/2 := by
    rw [← a]
    by_cases v : y%2=0
    · have f : 2*(shortcut y:ℝ) = y := by exact_mod_cast (by
        simp [shortcut,v]; omega : 2*shortcut y = y)
      norm_num [score,oddSteps,v]
      linarith only [f]
    have f : 2*(shortcut y:ℝ) = 3*y+1 := by exact_mod_cast (by
      simp [shortcut,v]; omega : 2*shortcut y = 3*y+1)
    norm_num [score,oddSteps,v]
    linarith only [f]
  rw [score_concat _ _ x y]
  have q : Path 1 (oddSteps 1 y) y z := ⟨a,rfl⟩
  linarith only [m,mul_le_mul_of_nonneg_left b (gain_pos 1 (oddSteps 1 y)).le,
    mul_le_mul_of_nonneg_left (gain_bound q) h]

end
end ConjectureLab.Collatz.Increments
