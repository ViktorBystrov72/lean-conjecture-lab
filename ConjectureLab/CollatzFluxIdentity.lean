module

public import ConjectureLab.CollatzFluxDrops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A conservation identity with one term per escaping component

Reindex the sum of local losses by chain and age. All terms
are nonnegative and all sums of drops converge, even if the
sum of the all-time maxima themselves diverges.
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

theorem initial_nonneg (x : ℕ) : 0 ≤ initial x := by
  unfold initial
  split
  · exact full_nonneg _
  exact le_rfl

theorem initial_le (x : ℕ) : initial x ≤ supply x := by
  rw [← stock_start,stock]
  split
  · exact (carried_start x).le
  exact supply_nonneg _

theorem initial_sum : Summable initial :=
  Summable.of_nonneg_of_le initial_nonneg initial_le supply_sum.summable

theorem remainder_nonneg (x : ℕ) : 0 ≤ remainder x := by
  unfold remainder
  split
  · exact sq_nonneg _
  exact le_rfl

theorem remainder_le (x : ℕ) : remainder x ≤ initial x := by
  have h : 0 ≤ ∑' i, drop (x,i) := tsum_nonneg (fun i => drop_nonneg _)
  rwa [(drop_sum x).tsum_eq,sub_nonneg] at h

theorem remainder_sum : Summable remainder :=
  Summable.of_nonneg_of_le remainder_nonneg remainder_le initial_sum

def rate : ℝ := ∑' x, remainder x

theorem double_sum : HasSum drop ((∑' x, initial x) - rate) := by
  have a : HasSum (fun x => ∑' i, drop (x,i)) ((∑' x, initial x) - rate) :=
    (initial_sum.hasSum.sub remainder_sum.hasSum).congr_fun fun x => (drop_sum x).tsum_eq
  have h : Summable drop := (summable_prod_of_nonneg drop_nonneg).mpr
    ⟨fun x => (drop_sum x).summable,a.summable⟩
  exact h.tsum_prod.trans a.tsum_eq ▸ h.hasSum

theorem split_loss (y : ℕ) :
    loss full y = supply y - initial y + incoming localDrop y := by
  have a : localDrop = full - sent := rfl
  rw [full_loss,a,incoming_sub]
  linarith only [partition y]

theorem conservation : HasSum (loss full) (1-rate) := by
  have h := incoming_sum (account_vertex.mp double_sum)
  have r := (supply_sum.sub initial_sum.hasSum).add h
  rw [show 1-(∑' x,initial x)+((∑' x,initial x)-rate) = 1-rate by ring] at r
  exact r.congr_fun split_loss

end
end Flux
end ConjectureLab.Collatz
