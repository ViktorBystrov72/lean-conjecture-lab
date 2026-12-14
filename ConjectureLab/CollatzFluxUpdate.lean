module

public import ConjectureLab.CollatzFluxParents
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Maximum at a target and the mass lost there

Keep the largest arrival, including the new supply at the
target. Both the amount kept and the amount lost increase
when any of the parent values increases.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Flux

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

open Midpoints Periods

variable {H : ℕ} {A : Finset ℕ}

open Peaks

variable {F G : ℕ → ℝ} {α β : ℝ}

def update (F : ℕ → ℝ) (y : ℕ) : ℝ :=
  max (supply y) (max (discount (2*y)*F (2*y)) (side (fun x => discount x * F x) y))

def loss (F : ℕ → ℝ) (y : ℕ) : ℝ := supply y + incoming F y - update F y

theorem update_le_iff : update F y ≤ α ↔
    supply y ≤ α ∧ ∀ x, shortcut x = y → discount x * F x ≤ α := by
  rw [update,max_le_iff,max_le_iff]
  constructor
  · rintro ⟨s,a,b⟩
    refine ⟨s,fun x h => ?_⟩
    rcases parents h with rfl|⟨m,rfl⟩
    · exact a
    rwa [side,ite_eq_left m] at b
  rintro ⟨s,h⟩
  refine ⟨s,h _ (even_rule y).1,?_⟩
  unfold side
  split
  · exact h _ (from_side ‹_›)
  exact (supply_nonneg _).trans s

theorem update_supply (F : ℕ → ℝ) (y : ℕ) : supply y ≤ update F y :=
  (update_le_iff.mp le_rfl).1

theorem update_parent (F : ℕ → ℝ) (h : shortcut x = y) :
    discount x * F x ≤ update F y := (update_le_iff.mp le_rfl).2 x h

theorem update_mono (h : F ≤ G) : update F ≤ update G := by
  intro y
  refine update_le_iff.mpr ⟨update_supply _ _,fun x hx => ?_⟩
  exact (mul_le_mul_of_nonneg_left (h x) (discount_nonneg x)).trans (update_parent G hx)

theorem loss_mono (h : F ≤ G) : loss F ≤ loss G := by
  intro y
  have b : update G y ≤ update F y + incoming (G-F) y := by
    refine update_le_iff.mpr ⟨(update_supply _ _).trans
      (le_add_of_nonneg_right (incoming_nonneg (sub_nonneg.mpr h) y)),fun x hx => ?_⟩
    have a := le_incoming (sub_nonneg.mpr h) hx
    have l := mul_le_of_le_one_left (sub_nonneg.mpr (h x)) (discount_lt x).le
    rw [Pi.sub_apply] at a
    linarith only [a,l,update_parent F hx]
  rw [incoming_sub] at b
  unfold loss
  linarith only [b]

@[simp] theorem update_zero : update 0 = supply := by
  funext y
  refine le_antisymm (update_le_iff.mpr ⟨le_rfl,?_⟩) (update_supply _ _)
  intro x _
  simpa using supply_nonneg y

@[simp] theorem loss_zero : loss 0 = 0 := by
  funext y
  simp [loss,incoming,side]

theorem loss_nonneg (h : 0 ≤ F) : 0 ≤ loss F := loss_zero.symm.trans_le (loss_mono h)

end
end Flux
end ConjectureLab.Collatz
