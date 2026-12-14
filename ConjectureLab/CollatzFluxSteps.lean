module

public import ConjectureLab.CollatzFluxUpdate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Iteration from zero and the total increment

At horizon N every arrival of time less than N is allowed.
The sum remains finite. Each unit supplied either contributes
to the increment in the sum or is lost at its target.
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

def stage : ℕ → ℕ → ℝ
  | 0 => 0
  | n+1 => update (stage n)

theorem stage_nonneg (n : ℕ) : 0 ≤ stage n := by
  cases n with
  | zero => exact le_rfl
  | succ k => exact fun y => (supply_nonneg y).trans (update_supply _ y)

theorem stage_mono : Monotone stage := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact stage_nonneg _
  | succ k ih => exact update_mono ih

theorem update_sum (h : 0 ≤ F) (hf : Summable F) : Summable (update F) := by
  exact Summable.of_nonneg_of_le
    (fun y => (supply_nonneg y).trans (update_supply F y))
    (fun y => sub_nonneg.mp (loss_nonneg h y))
    (supply_sum.add (incoming_sum hf.hasSum)).summable

theorem stage_sum (n : ℕ) : Summable (stage n) := by
  induction n with
  | zero => exact summable_zero
  | succ k ih => exact update_sum (stage_nonneg _) ih

def total (n : ℕ) : ℝ := ∑' y, stage n y

def increment (n : ℕ) : ℝ := total (n+1) - total n

theorem increment_nonneg (n : ℕ) : 0 ≤ increment n :=
  sub_nonneg.mpr ((stage_sum _).tsum_le_tsum
    (stage_mono (Nat.le_succ n)) (stage_sum _))

theorem accounting (n : ℕ) : HasSum (loss (stage n)) (1-increment n) := by
  have h : HasSum (stage n) (total n) := (stage_sum n).hasSum
  have z : HasSum (update (stage n)) (total (n+1)) := (stage_sum (n+1)).hasSum
  rw [increment,show 1-(total (n+1)-total n) = 1 + total n - total (n+1) by ring]
  exact (supply_sum.add (incoming_sum h)).sub z

theorem increment_anti : Antitone increment := by
  intro i j hij
  have a := (accounting i).summable.tsum_le_tsum
    (loss_mono (stage_mono hij)) (accounting j).summable
  rwa [(accounting i).tsum_eq,(accounting j).tsum_eq,sub_le_sub_iff_left] at a

end
end Flux
end ConjectureLab.Collatz
