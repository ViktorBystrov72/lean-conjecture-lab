module

public import ConjectureLab.CollatzHarmonicBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A strictly decreasing sequence of rational upper bounds

At depth 5k it suffices to keep starts below 32^k. The
new starts allowed in the next block cost less than the drop
in the explicit remainder. All upper bounds have the same
limit as the odd-target sums.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace OddMass
open Finset

noncomputable section

open SlopeLaw InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

def upper (k : ℕ) := prefixMass (5*k) k + error k

theorem upper_band (k : ℕ) : row (5*k) ≤ upper k ∧ upper k ≤ row (5*k) + error k :=
  ⟨row_le _ _,add_le_add (prefix_le _ _) le_rfl⟩

theorem upper_later (h : 5*k ≤ d) : row d ≤ upper k :=
  (row_le d k).trans (add_le_add (prefix_later h le_rfl) le_rfl)

theorem upper_converges : Tendsto upper atTop (nhds massLimit) := by
  have h : Tendsto (fun k : ℕ => 5*k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k (by decide : 0 < 5)) tendsto_id
  have c := row_limit.comp h
  have r := c.add error_zero
  rw [add_zero] at r
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le c r
    (fun k => (upper_band k).1) (fun k => (upper_band k).2)

theorem prefix_step (d k : ℕ) :
    prefixMass d (k+1) ≤ prefixMass d k + 64*(243/256:ℝ)^k := by
  classical
  have le : 32^k ≤ (32:ℕ)^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
  let s := Ico (32^k) (32^(k+1))
  have h : ∑ x ∈ s, envelope x ≤ 64*(243/256:ℝ)^k := by
    unfold envelope
    rw [← sum_filter]
    apply shell_charge (fun _ hx => (mem_filter.mp hx).2)
    · exact fun _ hx => (mem_Ico.mp (mem_filter.mp hx).1).1
    · exact fun _ hx => (mem_Ico.mp (mem_filter.mp hx).1).2
  rw [prefixMass,← sum_range_add_sum_Ico _ le]
  exact add_le_add le_rfl ((sum_le_sum (fun x _ => term_le d x)).trans h)

theorem upper_strict : StrictAnti upper := by
  apply strictAnti_nat_of_succ_lt
  intro k
  have h := prefix_step (5*(k+1)) k
  have b := prefix_later (d := 5*k) (n := 5*(k+1)) (k := k) (by omega) le_rfl
  rw [upper,upper,error,error,pow_succ]
  linarith only [h,b,show (0:ℝ) < (243/256)^k by positivity]

theorem limit_lt_upper (k : ℕ) : massLimit < upper k :=
  lt_of_le_of_lt (le_of_tendsto upper_converges
    ((eventually_ge_atTop (k+1)).mono fun _ h => upper_strict.antitone h))
    (upper_strict (Nat.lt_succ_self k))

theorem no_escape_iff_upper : NoEscape ↔ ∀ ε : ℝ, 0 < ε → ∃ k, upper k < ε := by
  refine ⟨fun h ε p => ?_,fun h => mass_zero_iff.mp ?_⟩
  · have l := upper_converges
    rw [mass_zero_iff.mpr h] at l
    exact (l.eventually (gt_mem_nhds p)).exists
  by_contra a
  obtain ⟨k,b⟩ := h _ (mass_nonnegative.lt_of_ne (Ne.symm a))
  exact (limit_lt_upper k).not_ge b.le

end
end OddMass
end ConjectureLab.Collatz
