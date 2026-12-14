module

public import ConjectureLab.CollatzFluxCertificates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exact convergence with two increasing cutoffs

The horizon and height cutoff may go to infinity independently.
Pointwise stabilization on any prescribed finite block suffices
for the upper estimate.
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

theorem bound_mono (h : 0 ≤ F) : Antitone (bound F) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [bound_step]
  exact sub_le_self _ (loss_nonneg h _)

theorem stable_block (B : ℕ) :
    ∀ᶠ n in atTop, bound (stage n) B = bound full B := by
  have a : ∀ᶠ n in atTop, ∀ y ∈ range (B+1), loss (stage n) y = loss full y :=
    (eventually_all_finset _).mpr fun y _ => stable_loss y
  exact a.mono fun _ h => congrArg (fun r : ℝ => 1-r) (sum_congr rfl h)

theorem two_cutoffs {a b : ℕ → ℕ} (ha : Tendsto a atTop atTop)
    (hb : Tendsto b atTop atTop) :
    Tendsto (fun n => bound (stage (a n)) (b n)) atTop (nhds rate) := by
  apply tendsto_order.2
  constructor
  · exact fun _ l => Eventually.of_forall fun n => l.trans (rate_lt_bound (stage_le _) _)
  intro c l
  obtain ⟨B,r⟩ := (bound_limit.eventually (gt_mem_nhds l)).exists
  filter_upwards [ha.eventually (stable_block B),hb.eventually (eventually_ge_atTop B)]
    with n m z
  exact ((bound_mono (stage_nonneg (a n)) z).trans_eq m).trans_lt r

theorem certificate_limit : Tendsto certificate atTop (nhds rate) :=
  two_cutoffs tendsto_id tendsto_id

theorem all_lost : NoEscape ↔ HasSum (loss full) 1 := by
  constructor
  · intro h
    simpa only [rate_zero.mpr h,sub_zero] using conservation
  intro h
  have a := conservation.unique h
  exact rate_zero.mp (by linarith only [a])

theorem small_certificate : NoEscape ↔ ∀ ε : ℝ, 0 < ε → ∃ n, certificate n < ε := by
  constructor
  · intro h ε p
    have t := certificate_limit
    rw [rate_zero.mpr h] at t
    exact (t.eventually (gt_mem_nhds p)).exists
  intro h
  by_contra l
  have r : 0 < rate := rate_nonneg.lt_of_ne (Ne.symm (mt rate_zero.mp l))
  obtain ⟨n,a⟩ := h rate r
  exact (rate_lt n).not_ge a.le

end
end Flux
end ConjectureLab.Collatz
