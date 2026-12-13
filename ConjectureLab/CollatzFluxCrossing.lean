module

public import ConjectureLab.CollatzFluxBoundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An exact expression using only boundary crossings

The missing part of the unit supply above B is 1/(B+1).
After adding it to the net outward mass, the result decreases
strictly to the escape rate.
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

theorem supply_tail (B : ℕ) :
    1 - ∑ y ∈ range (B+1), supply y = (1:ℝ)/(B+1) := by
  induction B with
  | zero => norm_num
  | succ B ih =>
    rw [sum_range_succ,← sub_sub,ih,supply]
    push_cast
    field_simp
    ring

theorem net_eq (F : ℕ → ℝ) (B : ℕ) :
    (∑ x ∈ range (B+1), F x) - (∑ y ∈ range (B+1), incoming F y) =
      (∑ x ∈ outward B, F x) - ∑ x ∈ inward B, F x := by
  have a : Disjoint (inside B) (outward B) := by
    rw [disjoint_left]
    exact fun _ h m => (not_lt_of_ge (mem_filter.mp h).2) (mem_filter.mp m).2
  have b : Disjoint (inside B) (inward B) := by
    rw [disjoint_left]
    exact fun _ h m => (not_lt_of_ge (Nat.le_of_lt_succ
      (mem_range.mp (mem_filter.mp h).1))) (mem_filter.mp m).2.1
  rw [← total_landing,split_outward,split_inward,sum_union a,sum_union b]
  ring

def net (B : ℕ) : ℝ := (∑ x ∈ outward B, full x) - ∑ x ∈ inward B, full x

theorem balance (B : ℕ) : bound full B = (1:ℝ)/(B+1) + net B := by
  simp only [bound,full_loss,sum_sub_distrib,sum_add_distrib]
  rw [net,← net_eq,← supply_tail]
  ring

theorem net_limit : Tendsto net atTop (nhds rate) := by
  have h := bound_limit.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [sub_zero] at h
  exact h.congr' (Eventually.of_forall fun n => by
    rw [balance]
    ring)

theorem lower_net (B : ℕ) : rate - (1:ℝ)/(B+1) < net B := by
  have h := rate_lt_bound (le_refl full) B
  rw [balance] at h
  linarith only [h]

theorem no_outflow : NoEscape ↔ Tendsto net atTop (nhds 0) :=
  ⟨fun h => (rate_zero.mpr h) ▸ net_limit,
    fun h => rate_zero.mp (tendsto_nhds_unique net_limit h)⟩

end
end Flux
end ConjectureLab.Collatz
