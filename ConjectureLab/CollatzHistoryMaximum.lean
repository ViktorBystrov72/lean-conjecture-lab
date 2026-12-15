module

public import ConjectureLab.CollatzHistoryLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A backward history attaining the supremum over all finite unit paths
-/

@[expose] public section
namespace ConjectureLab.Collatz.Histories

open Finset Filter Partners Frontier Savings Spectrum DyadicMin Increments InverseMass Periods Profiles
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

variable {w : ℕ → ℕ}

theorem winner (u : ¬3 ∣ z) :
    ∃ x, ¬3 ∣ x ∧ shortcut x = z ∧ via x = ceiling z := by
  have e : shortcut (2*z) = z := by simp [shortcut]
  rw [equation u,Increments.candidates]
  split
  next h =>
    rcases le_total (via (2*z)) (via (Census.parent z)) with l|l
    · exact ⟨_,h.2,Flux.from_side h.1,(max_eq_right l).symm⟩
    exact ⟨2*z,by omega,e,(max_eq_left l).symm⟩
  exact ⟨2*z,by omega,e,rfl⟩

theorem History.maximum (h : History z w) :
    value w = ceiling z ↔ ∀ i, via (w (i+1)) = ceiling (w i) := by
  rw [h.cap_eq]
  constructor
  · intro b i
    have r := (b (i+1)).trans (b i).symm
    rw [h.cap_succ,cap,width] at r
    exact mul_left_cancel₀ (show slope w i ≠ 0 from (gain_pos _ _).ne') (add_left_cancel r)
  intro b i
  induction i with
  | zero => exact h.cap_zero
  | succ i ih =>
    rw [h.cap_succ,b]
    exact ih

def parent (z : ℕ) : ℕ := if u : ¬3 ∣ z then (winner u).choose else 2*z

theorem parent_spec (u : ¬3 ∣ z) :
    ¬3 ∣ parent z ∧ shortcut (parent z) = z ∧ via (parent z) = ceiling z := by
  rw [parent,dite_eq_left u]
  exact (winner u).choose_spec

def branch (z : ℕ) : ℕ → ℕ
  | 0 => z
  | i+1 => parent (branch z i)

theorem branch_unit (u : ¬3 ∣ z) (i : ℕ) : ¬3 ∣ branch z i := by
  induction i with
  | zero => exact u
  | succ _ ih => exact (parent_spec ih).1

theorem branch_spec (u : ¬3 ∣ z) : History z (branch z) ∧ value (branch z) = ceiling z := by
  have h : History z (branch z) :=
    ⟨rfl,fun i => (parent_spec (branch_unit u i)).2.1,branch_unit u⟩
  exact ⟨h,h.maximum.mpr fun i => (parent_spec (branch_unit u i)).2.2⟩

theorem greatest (u : ¬3 ∣ z) :
    IsGreatest {a | ∃ w, History z w ∧ value w = a} (ceiling z) := by
  refine ⟨⟨_,branch_spec u⟩,?_⟩
  rintro _ ⟨w,h,rfl⟩
  exact h.bounds.2

end
end ConjectureLab.Collatz.Histories
