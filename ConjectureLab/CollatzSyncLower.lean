module

public import ConjectureLab.CollatzSyncCube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform survival estimate from the first and third moments
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

theorem tangent (P : Node) (r : ℝ) (h : 0 ≤ r) :
    3*r^2*level P ≤ level P^3 + 2*r^3*live P := by
  rcases Nat.eq_zero_or_pos P.gap with l|l
  · rw [show level P = 0 by simp [level,l]]
    simpa only [mul_zero,zero_pow (by decide : 3 ≠ 0),zero_add] using
      (mul_nonneg (by positivity : 0 ≤ 2*r^3) (live_nonneg P))
  rw [live_eq,yes (Or.inl l.ne')]
  have v : 0 ≤ level P := Nat.cast_nonneg _
  linarith only [mul_nonneg (sq_nonneg (level P-r)) (by linarith : 0 ≤ level P+2*r)]

theorem pair_lower (P : Node) (l : 0 < P.gap) (t : ℕ) :
    level P ≤ √(level P^2 + 3*t) * walk t P live := by
  let r := √(level P^2 + 3*t)
  have p : 0 < level P := by unfold level; positivity
  have z : 0 < r := by unfold r; positivity
  have e : r^2 = level P^2 + 3*t := sq_sqrt (by positivity)
  have h := (walk t P).mono (fun Q => tangent Q r z.le)
  rw [Mass.scale,Mass.plus,Mass.scale] at h
  have f := third_moment P l t
  rw [← e] at f
  have b : level P ≤ walk t P level := level_inc P (Nat.zero_le _)
  apply b.trans
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*r^2)
  change _ ≤ 2*r^2*(r*walk t P live)
  linarith only [h,f]

end
end ConjectureLab.Collatz.Synchronization
