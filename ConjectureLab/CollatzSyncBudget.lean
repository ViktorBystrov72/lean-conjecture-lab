module

public import ConjectureLab.CollatzSyncHome
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform bound on occupation of the nonabsorbed zero level
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

/-- The numerical constants serve only to give a finite cutoff. -/
def reserve : ℝ := 2*(2^153*153)+1

theorem reserve_pos : 0 < reserve := by unfold reserve; positivity

theorem distant (P : Node) (l : P.gap=0)
    (h : ¬(P.x ≤ P.y+2^50 ∧ P.y ≤ P.x+2^50)) : 16200000 ≤ energy P := by
  have b : (2:ℝ)^50 ≤ |(P.y:ℝ)-P.x| := by
    rw [le_abs]
    rcases (by omega : P.x + 2^50 ≤ P.y ∨ P.y + 2^50 ≤ P.x) with a|a
    · left
      have g : (P.x:ℝ) + 2^50 ≤ P.y := by exact_mod_cast a
      linarith only [g]
    right
    have g : (P.y:ℝ) + 2^50 ≤ P.x := by exact_mod_cast a
    linarith only [g]
  rw [energy,amplitude,offset,diff,l,weight_one,pow_zero,div_one,one_mul]
  exact le_sqrt_of_sq_le ((by norm_num : (16200000:ℝ)^2 ≤ 2^50).trans b)

theorem zero_cover (P : Node) :
    16200000*home P ≤ 16200000*near (2^50) P + energy P := by
  unfold home near
  by_cases e : P.gap = 0 ∧ P.x ≠ P.y
  · rw [yes e]
    by_cases l : P.x ≤ P.y+2^50 ∧ P.y ≤ P.x+2^50
    · rw [yes ⟨e.1,e.2,l⟩]
      exact le_add_of_nonneg_right (energy_nonneg _)
    exact (show 16200000*1 ≤ energy P by simpa only [mul_one] using distant P e.1 l).trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) (mark_nonneg _)))
  rw [no e,mul_zero]
  exact add_nonneg (mul_nonneg (by norm_num) (mark_nonneg _)) (energy_nonneg _)

theorem uniform (t : ℕ) : spent t edge home ≤ reserve := by
  have l := (spent t edge).mono zero_cover
  rw [Mass.scale,Mass.plus,Mass.scale] at l
  have h := near_bound (by decide : 2^50 < 2^51) edge t
  unfold reserve
  norm_num at l h ⊢
  linarith only [l,h,energy_control t]

theorem level_bound (t : ℕ) : walk t edge level ≤ reserve := by
  rw [level_eq,show level edge = 0 by simp [level,edge],zero_add]
  exact (home_time t).trans (uniform t)

end
end ConjectureLab.Collatz.Synchronization
