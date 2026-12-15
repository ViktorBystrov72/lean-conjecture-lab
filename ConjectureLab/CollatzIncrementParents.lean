module

public import ConjectureLab.CollatzIncrementSupremum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two immediate parents in the limiting equation
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open InverseMass

def via (x : ℕ) : ℝ := if x%2=0 then ceiling x / 2 else (1+3*ceiling x)/2

def candidates (z : ℕ) : ℝ :=
  if z%3=2 ∧ ¬3 ∣ Census.parent z then
    max (via (2*z)) (via (Census.parent z))
  else via (2*z)

theorem via_eq (x : ℕ) :
    via x = score (oddSteps 1 x) 1 x (shortcut x) + gain 1 (oddSteps 1 x) * ceiling x := by
  rw [via,score_gain]
  split
  next h =>
    have e : 2*(shortcut x:ℝ) = (x:ℝ) := by
      exact_mod_cast (by simp [shortcut,h]; omega : 2*shortcut x = x)
    norm_num [oddSteps,h,gain]
    linarith only [e]
  next h =>
    have e : 2*(shortcut x:ℝ) = 3*x+1 := by
      exact_mod_cast (by simp [shortcut,h]; omega : 2*shortcut x = 3*x+1)
    norm_num [oddSteps,h,gain]
    linarith only [e]

theorem via_le (u : ¬3 ∣ x) (e : shortcut x = z) : via x ≤ ceiling z := by
  rw [via_eq,← e]
  exact propagate u (show Path 1 (oddSteps 1 x) x (shortcut x) from ⟨rfl,rfl⟩)

theorem via_candidate (u : ¬3 ∣ x) (e : shortcut x = z) : via x ≤ candidates z := by
  rw [candidates]
  rcases Flux.parents e with rfl|⟨m,rfl⟩
  · split
    · exact le_max_left _ _
    exact le_rfl
  rw [ite_eq_left (show z%3=2 ∧ ¬3 ∣ Census.parent z from ⟨m,u⟩)]
  exact le_max_right _ _

theorem candidate_nonneg (u : ¬3 ∣ z) : 0 ≤ candidates z := by
  have v : ¬3 ∣ 2*z := by omega
  apply le_trans _ (via_candidate v (by simp [shortcut] : shortcut (2*z) = z))
  simp only [via,Nat.mul_mod_right,↓reduceIte]
  exact div_nonneg (ceiling_bounds v).1 (by norm_num)

/-- An odd parent divisible by three can never start an arbitrarily long
inverse history. Only unit parents occur in the limit. -/
theorem equation (u : ¬3 ∣ z) : ceiling z = candidates z := by
  apply le_antisymm
  · apply (ceiling_lub u).2
    rintro _ ⟨d,t,x,v,p,rfl⟩
    cases t with
    | zero =>
      obtain ⟨rfl,rfl⟩ := p
      simpa [score,orbit,oddSteps] using candidate_nonneg u
    | succ t =>
      obtain ⟨rfl,rfl⟩ := p
      rw [shortcut_orbit_add t 1,oddSteps_add t 1,score_concat _ _ x (orbit shortcut t x)]
      apply le_trans _ (via_candidate (unit_orbit v t) rfl)
      rw [via_eq]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (unit_score v (show Path t (oddSteps t x) x (orbit shortcut t x) from ⟨rfl,rfl⟩))
        (gain_pos _ _).le)
  have a := via_le (by omega : ¬3 ∣ 2*z) (by simp [shortcut] : shortcut (2*z) = z)
  rw [candidates]
  split
  next h => exact max_le a (via_le h.2 (Flux.from_side h.1))
  exact a

end
end ConjectureLab.Collatz.Increments
