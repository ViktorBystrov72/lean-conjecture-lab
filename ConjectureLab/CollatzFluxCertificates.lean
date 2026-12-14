module

public import ConjectureLab.CollatzFluxSpeed
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Finite decreasing upper bounds for the escape rate

Measure losses only at targets up to a chosen height. Any
finite list of witnessed lower bounds on arrival masses is
enough. Increasing either the horizon or the cutoff can only
improve the certificate.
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

def bound (F : ℕ → ℝ) (B : ℕ) := 1 - ∑ y ∈ range (B+1), loss F y

def certificate (n : ℕ) := bound (stage n) n

theorem bound_compare (h : F ≤ G) (B : ℕ) : bound G B ≤ bound F B :=
  sub_le_sub_left (sum_le_sum (fun y _ => loss_mono h y)) _

theorem bound_step (F : ℕ → ℝ) (B : ℕ) :
    bound F (B+1) = bound F B - loss F (B+1) := by
  rw [bound,bound,sum_range_succ]
  ring

theorem bound_limit : Tendsto (bound full) atTop (nhds rate) := by
  have h := (conservation.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_sub 1
  rw [sub_sub_cancel] at h
  exact h

theorem bound_strict : StrictAnti (bound full) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [bound_step]
  exact sub_lt_self _ (full_loss_pos (Nat.succ_pos _))

theorem rate_lt_bound (h : F ≤ full) (B : ℕ) : rate < bound F B := by
  have a := le_of_tendsto bound_limit
    ((eventually_ge_atTop (B+1)).mono fun _ l => bound_strict.antitone l)
  exact (a.trans_lt (bound_strict (Nat.lt_succ_self B))).trans_le (bound_compare h B)

theorem supply_loss (hy : 0 < y) : 0 < loss supply y := by
  have p := supply_pos (by omega : 0 < 2*y)
  have b := le_incoming (show 0 ≤ supply from supply_nonneg) (even_rule y).1
  have a := p.trans_le b
  rw [loss,sub_pos,update, max_lt_iff,max_lt_iff]
  have e (x : ℕ) (hx : shortcut x = y) :
      discount x * supply x < supply y + incoming supply y :=
    lt_add_of_pos_of_le (supply_pos hy) ((mul_le_of_le_one_left
      (supply_nonneg _) (discount_lt x).le).trans (le_incoming
        (show 0 ≤ supply from supply_nonneg) hx))
  refine ⟨lt_add_of_pos_right _ a,e _ (even_rule _).1,?_⟩
  unfold side
  split
  · exact e _ (from_side ‹_›)
  exact add_pos (supply_pos hy) a

theorem certificate_strict : StrictAnti certificate := by
  apply strictAnti_nat_of_succ_lt
  intro n
  have b : supply ≤ stage (n+1) := by
    rw [← update_zero]
    exact update_mono (stage_nonneg _)
  have h := (supply_loss (Nat.succ_pos n)).trans_le (loss_mono b _)
  rw [certificate,certificate,bound_step]
  exact (sub_lt_self _ h).trans_le (bound_compare (stage_mono (Nat.le_succ n)) n)

theorem rate_lt (n : ℕ) : rate < certificate n := rate_lt_bound (stage_le n) n

end
end Flux
end ConjectureLab.Collatz
