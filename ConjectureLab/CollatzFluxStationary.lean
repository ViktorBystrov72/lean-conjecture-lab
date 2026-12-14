module

public import ConjectureLab.CollatzFluxArrivals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Stationarity of the all-time maximum

At a fixed target only two parent values enter the update and
both eventually stabilize. No uniform horizon is assumed.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Flux

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

open Midpoints

variable {H : ℕ} {A : Finset ℕ}

open Peaks

variable {F G : ℕ → ℝ} {α β : ℝ}

theorem stable (y : ℕ) : ∀ᶠ n in atTop, stage n y = full y := by
  rcases eq_or_ne y 0 with rfl|h
  · simp
  exact (eventually_gt_atTop (clock y)).mono fun _ l => stage_at (Nat.pos_of_ne_zero h) l

theorem stationary : update full = full := by
  funext y
  have a : update full y ≤ full y := by
    refine update_le_iff.mpr ⟨?_,fun x hx => ?_⟩
    · rw [← update_zero]
      exact stage_le 1 y
    obtain ⟨n,h⟩ := (stable x).exists
    rw [← h]
    exact (update_parent _ hx).trans (stage_le (n+1) y)
  refine a.antisymm ?_
  obtain ⟨n,h,l⟩ := ((stable y).and (eventually_gt_atTop 0)).exists
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  rw [← h]
  exact update_mono (stage_le k) y

theorem stable_loss (y : ℕ) : ∀ᶠ n in atTop, loss (stage n) y = loss full y := by
  filter_upwards [stable (2*y),stable (2*(y/3)+1)] with n a b
  simp only [loss,update,incoming,side,a,b]

theorem full_loss (y : ℕ) : loss full y = supply y + incoming full y - full y := by
  rw [loss,stationary]

theorem full_loss_pos (hy : 0 < y) : 0 < loss full y := by
  rw [full_loss,sub_pos]
  by_cases a : full y ≤ supply y
  · have b := le_incoming (show 0 ≤ full from full_nonneg) (even_rule y).1
    exact a.trans_lt (lt_add_of_pos_right _ ((full_pos (by omega : 0 < 2*y)).trans_le b))
  have h : supply y < update full y := by rw [stationary]; exact lt_of_not_ge a
  obtain ⟨x,hx,e⟩ := parent_attains h
  rw [stationary] at e
  have l := mul_lt_of_lt_one_left (full_pos (source_pos (t := 1) hy hx)) (discount_lt x)
  have g := le_incoming (show 0 ≤ full from full_nonneg) hx
  linarith only [e,l,g,supply_nonneg y]

end
end Flux
end ConjectureLab.Collatz
