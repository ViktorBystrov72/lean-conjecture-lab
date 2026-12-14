module

public import ConjectureLab.CollatzProgressionDiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# First arrival rates and classes of a fixed visit to one

For every fixed modulus and fixed accuracy and multiplicity
parameters the first-arrival problem has the same critical rate
as the unrestricted inverse clock. The bound at the critical
base remains an open question.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Progressions
open Finset

noncomputable section

open Positions Frontier Partners Savings

variable {M t d k L b x y v i a : ℕ} {ρ : ℝ}

/-- The binary cost is 2^t with t in shortcut time. -/
def BatchRate (M k L b : ℕ) (ρ : ℝ) :=
  ∃ C : ℝ, 0<C ∧ ∀ d ≥ depth M+b,
    ∃ t, (2:ℝ)^t ≤ C*ρ^d ∧ ∀ x, ¬3 ∣ x → Batch M t d x k L b

theorem BatchRate.clock (h : BatchRate M k L b ρ) (hr : 1 ≤ ρ) : ClockRate ρ := by
  obtain ⟨C,p,g⟩ := h
  let A := (2:ℝ)^(4*(depth M+b))
  refine ⟨max C A,lt_of_lt_of_le p (le_max_left _ _),fun d => ?_⟩
  have r : 1 ≤ ρ^d := one_le_pow₀ hr
  by_cases l : depth M+b ≤ d
  · obtain ⟨t,le,f⟩ := g d l
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Batch.routes f).bound).trans
      (le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)))
  have lo : (2:ℝ)^worst d ≤ A := by
    unfold A
    exact pow_le_pow_right₀ (by norm_num) (by have := (worst_bounds d).2; omega)
  exact (lo.trans (le_max_right _ _)).trans
    (le_mul_of_one_le_right (le_trans p.le (le_max_left _ _)) r)

theorem batch_rate (pm : 0<M) (hr : 3 < ρ) (l : 2 ≤ L) (w : allowance M+6*b ≤ k) :
    BatchRate M k L b ρ ↔ ClockRate ρ := by
  refine ⟨fun h => h.clock (by linarith),fun h => ?_⟩
  obtain ⟨C,cp,f⟩ := Fusion.tight_at_rate (h.rate hr)
  have p : 0 < C := by linarith
  refine ⟨(2:ℝ)^(k+L+1)*C,by positivity,fun d hd => ?_⟩
  have high := one_le_mul_of_one_le_of_one_le cp (one_le_pow₀ (by linarith : 1 ≤ ρ) (n := d))
  obtain ⟨j,lo,u⟩ := exists_nat_pow_near high (by norm_num : (1:ℝ) < 2)
  have T := f (by unfold depth at hd; omega : 0<d) u
  refine ⟨k+(j+1)+L,?_,fun x hx => batch_of_tight pm hx l T hd w⟩
  rw [show k+(j+1)+L=k+L+1+j by omega,pow_add 2 (k+L+1),mul_assoc]
  exact mul_le_mul_of_nonneg_left lo (by positivity)

theorem batch_endpoint (pm : 0<M) (l : 2 ≤ L) (w : allowance M+6*b ≤ k) :
    BatchRate M k L b critical ↔ ClockRate critical :=
  batch_rate pm critical_gt_three l w

theorem depth_le (pm : 0<M) : depth M ≤ allowance M := by
  unfold depth allowance
  exact (show 2*Nat.clog 3 M+6 ≤ 370669+16*Nat.clog 3 M by omega).trans
    (Nat.le_mul_of_pos_right _ pm)

theorem label_batch (a : ℕ) :
    ∃ A : ℕ, ∀ {M i d k L b : ℕ}, 0<M → 2 ≤ L → allowance M+6*b ≤ k →
      A+210*(k+L) ≤ d → ∃ t, t+2*a=i+2*d ∧ Batch M t d 1 k L b := by
  obtain ⟨K,h⟩ := batch_uniform
  refine ⟨210*(K+2*a),?_⟩
  intro M i d k L b pm l w hi
  have g := depth_le pm
  exact ⟨i+2*d-2*a,by omega,h pm (by decide) l (by omega) w
    (by unfold Routing.clock; omega)⟩

end
end Progressions
end ConjectureLab.Collatz
