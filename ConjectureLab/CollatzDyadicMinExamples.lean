module

public import ConjectureLab.CollatzDyadicMinVisit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reading the minimum after first arrival and a strict improvement over integer partners
-/

@[expose] public section
namespace ConjectureLab.Collatz.DyadicMin

open Finset Filter Partners Frontier Savings Spectrum
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


theorem first_minimum (c : Delays.Clock x t d) :
    Attains x j ↔ d ≤ j := by
  have h := (reaches_iff_grow c.pos).mpr ⟨d,t,c.hit⟩
  rw [attains_iff c.pos h]
  refine ⟨fun ⟨s,e⟩ => (c.member.mp e).1,?_⟩
  intro l
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  exact ⟨_,c.later _⟩

theorem final_digits (c : Delays.Clock x t d) (i : ℕ) :
    low (d+i) x = 2^(d+t+3*i) ∧ (Exact (d+i) x k ↔ 2*d ≤ k+t) := by
  refine ⟨(power_formula (c.later i)).trans (by congr 1; omega),?_⟩
  rcases Nat.eq_zero_or_pos (d+i) with eq|h
  · have e : d = 0 := by omega
    have b (n : ℕ) : left 0 n = n := left_image 0 n
    rw [eq]
    simp [Exact,low,b,e]
  have r : Read (d+i) x (t+2*i) 1 := ⟨by rw [c.later,mul_one],by decide⟩
  rw [denominator h c.pos r,Nat.mod_eq_of_lt (Nat.one_lt_pow h.ne' (by decide)),one_clock h]
  omega

theorem strict_example : left 3 25 = 25 ∧ Drop 3 25 ∧
    orbit grow 3 49 = 2*orbit grow 3 25 := by
  have a : orbit grow 3 25 = 2^6*11 :=
    image_of_path (by unfold Partners.Path; decide +kernel)
  have b : orbit grow 3 49 = 2*orbit grow 3 25 := by
    rw [a,← mul_assoc]
    exact image_of_path (show Path 7 3 49 11 by unfold Partners.Path; decide +kernel)
  refine ⟨le_antisymm (left_self _ _) ?_,(drop_iff (by decide)).mpr
    ⟨1,49,by decide,b⟩,b⟩
  have h : ∀ y < 25, orbit shortcut 6 y = 11 → oddSteps 6 y ≠ 3 := by decide +kernel
  have p := path_to_odd (left_pos (by decide : 0 < 25) 3)
    ((left_image _ _).trans a) (by decide)
  exact le_of_not_gt fun l => h _ l p.1 p.2

end
end ConjectureLab.Collatz.DyadicMin
