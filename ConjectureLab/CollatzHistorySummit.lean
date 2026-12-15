module

public import ConjectureLab.CollatzHistoryWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The variational formula for an escaping component
-/

@[expose] public section
namespace ConjectureLab.Collatz.Histories

open Finset Filter Partners Frontier Savings Spectrum DyadicMin Increments InverseMass Periods Profiles
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

variable {w : ℕ → ℕ}

theorem History.summit_eq (h : History z w) (a : InjectiveOrbit z) :
    weightSum z w = 3 * summit z ↔
    bound z = summit z ∧ ∀ i, via (w (i+1)) = ceiling (w i) := by
  rw [h.weight_eq a,← h.maximum,← h.reward_eq a]
  have l := h.reward_le
  have b := bound_le h.target
  constructor
  · intro e
    exact ⟨by linarith only [l,b,e],by linarith only [l,b,e]⟩
  rintro ⟨f,g⟩
  rw [g,f]

def sums (n : ℕ) : Set ℝ :=
  {r | ∃ (z : ℕ) (c : ℤ) (w : ℕ → ℕ), Aligned n c z ∧ History z w ∧ weightSum z w = r}

theorem attainment (p : 0 < n) (a : InjectiveOrbit n) :
    ∃ i w, History (orbit shortcut i n) w ∧
      weightSum (orbit shortcut i n) w = 3 * summit n ∧
      ∀ m, ∃ j ≥ m, w (j+1) % 2 = 1 := by
  obtain ⟨i,b,_,h⟩ := late_base p 0
  obtain ⟨f,e⟩ := branch_spec h.unit
  refine ⟨i,_,f,?_,f.unbounded_odds e⟩
  rw [f.weight_eq (a.tail i),branch_reward h.unit,← summit_tail p i,summit_exact h]
  rfl

/-- The maximum counts the odd vertices on one two-sided shortcut path.
The forward and backward series both converge. -/
theorem variational (p : 0 < n) (a : InjectiveOrbit n) :
    IsGreatest (sums n) (3 * summit n) := by
  constructor
  · obtain ⟨i,w,h,b,_⟩ := attainment p a
    exact ⟨_, -(oddSteps i n:ℤ),w,⟨i,0,rfl,by simp [oddSteps]⟩,h,b⟩
  rintro _ ⟨z,c,w,g,h,rfl⟩
  have v := h.target
  rw [h.weight_eq (g.injective a),← g.summit p (by omega)]
  exact mul_le_mul_of_nonneg_left (h.reward_le.trans (bound_le v)) (by norm_num)

theorem unit_mark_lt (u : ¬3 ∣ x) (a : InjectiveOrbit x) : mark x < summit x :=
  (mark_strict u a).trans_le (bound_le u)

end
end ConjectureLab.Collatz.Histories
