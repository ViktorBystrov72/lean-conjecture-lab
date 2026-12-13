module

public import ConjectureLab.CollatzInverseFirst
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A uniform bound for all shortest first arrivals

If every ancestor of a fixed target is large, the normalized sum over
the odd depths admitting a shortest first arrival is small. The target
can be on a cycle. Only these first arrivals enter the estimate.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace InverseMass
open Finset

noncomputable section

open Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

/-- No positive integer below this floor reaches y, even at time zero. -/
def Floor (m y : ℕ) : Prop := ∀ x t, orbit shortcut t x = y → m ≤ x

theorem floor_one (unit : ¬3 ∣ y) : Floor 1 y := by
  intro x t h
  by_contra! low
  have e := (halves t 0).1
  simp only [mul_zero] at e
  rw [show x=0 by omega,e] at h
  exact unit (by rw [← h]; exact dvd_zero _)

/-- At least one cheapest path at this depth hits y for the first time. -/
def Fresh (y d : ℕ) : Prop :=
  ∃ x, First y (cost d y) x ∧ oddSteps (cost d y) x = d

open Classical in
def initial (y d : ℕ) : ℝ := if Fresh y d then best y d else 0

theorem initial_nonneg (y d : ℕ) : 0 ≤ initial y d := by
  unfold initial
  split
  · exact (best_pos _ _).le
  · exact le_rfl

theorem initial_eq (h : Fresh y d) : initial y d = best y d := by
  simp [initial,h]

theorem cost_majorant (unit : ¬3 ∣ y) (low : Floor (32^k) y) :
    ∃ X : ℕ → ℕ, SparseTrace X ∧ ∀ d, 32^k ≤ X d ∧
      initial y d ≤ 2*(y : ℝ)*(1/(X d + (1:ℝ))) := by
  classical
  have single (i : ℕ) : ∃ x, (First y (cost i y) x ∨ 32^(i+1) ≤ x) ∧
      32^k ≤ x ∧ initial y i ≤ 2*(y : ℝ)*(1/(x + (1:ℝ))) := by
    by_cases h : Fresh y i
    · rw [initial_eq h]
      obtain ⟨x,p,c⟩ := h
      have path : Path (cost i y) i x y := ⟨p.1,c⟩
      refine ⟨x,.inl p,low _ _ p.1,?_⟩
      have px : (1:ℝ) ≤ x := by exact_mod_cast floor_one unit _ _ p.1
      have b : best y i * x ≤ (y : ℝ) := gain_bound path
      rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
      linarith only [b,mul_le_mul_of_nonneg_left px (best_pos y i).le]
    · refine ⟨32^(i+1)+32^k,.inr (Nat.le_add_right _ _),Nat.le_add_left _ _,?_⟩
      rw [initial,ite_eq_right h]
      positivity
  choose X hx using single
  exact ⟨X,first_sparse (cost_strict unit) (fun i => (hx i).1),fun i => (hx i).2⟩

theorem initial_sum (unit : ¬3 ∣ y) (low : Floor (32^k) y) (s : Finset ℕ) :
    ∑ i ∈ s, initial y i ≤ 2600*(y : ℝ)*(243/256:ℝ)^k := by
  obtain ⟨X,hx,a⟩ := cost_majorant unit low
  calc
    _ ≤ ∑ i ∈ s, 2*(y : ℝ)*(1/(X i + (1:ℝ))) := sum_le_sum fun i _ => (a i).2
    _ ≤ 2*(y : ℝ)*(1300*(243/256:ℝ)^k) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hx.reciprocal_tail s (fun i _ => (a i).1)) (by positivity)
    _ = _ := by ring

end
end InverseMass
end ConjectureLab.Collatz
