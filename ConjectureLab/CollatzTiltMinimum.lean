module

public import ConjectureLab.CollatzTiltLower
public import ConjectureLab.CollatzCoalescenceLeast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The minimum odd count for a growing interval is logarithmic up to a vanishing exponent
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

open Fusion (Run)
open Coalescence (minimum minimum_le)

variable {D : ℕ}

theorem attained (D : ℕ) : ∃ t x, Run t x D ∧ oddSteps t x = minimum D := by
  obtain ⟨t,x,g,b⟩ := Coalescence.feasible.mpr (Coalescence.minimum_nonempty D)
  exact ⟨t,x,g,b.antisymm (minimum_le g)⟩

theorem minimum_lower (v : 2^n ≤ D+1) : n ≤ minimum D := by
  obtain ⟨_,_,g,e⟩ := attained D
  exact (counts_lower g v).1.trans_eq e

theorem minimum_upper (p : 0 < q) (e : threshold q ≤ n) (v : D+1 ≤ 2^n) :
    minimum D ^ q ≤ n^(q+1) := by
  obtain ⟨t,_,b,h⟩ := uniform p e
  obtain ⟨x,_,_,s⟩ := h 0 (Nat.zero_le _) 0 (by decide)
  have g : Run t x D := fun i a => s x (Nat.ModEq.refl _) i (by omega)
  exact (Nat.pow_le_pow_left ((minimum_le g).trans (oddSteps_le _ _)) _).trans b

theorem minimum_order (p : 0 < q) :
    ∀ᶠ n in Filter.atTop, n ≤ minimum (2^n-1) ∧ minimum (2^n-1)^q ≤ n^(q+1) := by
  refine Filter.eventually_atTop.2 ⟨threshold q,?_⟩
  intro n h
  have := Nat.two_pow_pos n
  exact ⟨minimum_lower (by omega),minimum_upper p h (by omega)⟩

end
end ConjectureLab.Collatz.Tilt
