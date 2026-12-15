module

public import ConjectureLab.CollatzLinearRouteCandidate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing the two alternatives for a zero run
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearRoute

open Finset Route Real
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t l d r : ℕ} {a : Bool} {w v u : List Bool}
variable {e f : List ℤ} {z : ℝ}
def lengths (k h : ℕ) :=
  (range (2^h)).filter fun j => readout j=h ∧ j+h ≤ k

theorem mem_lengths : j ∈ lengths k h ↔ readout j=h ∧ j+h ≤ k := by
  rw [lengths,mem_filter,mem_range]
  exact ⟨And.right,fun g => ⟨by rw [← g.1]; exact readout_pow j,g⟩⟩

theorem atom_width (j t : ℕ) :
    (𝔼 u ∈ flips j, if width u = t then (1:ℝ) else 0) ≤ 256*(3/4:ℝ)^readout j := by
  let a := (t-162*j)/2
  apply le_trans _ (atom_scale (by omega : j < 164*(j+1)) a)
  rw [expect_eq_sum_div_card,card_flips,Nat.cast_pow,Nat.cast_ofNat,← count_heads]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro w hw
  rw [width_eq,mem_flips.mp hw]
  split
  · rw [show heads w = a by unfold a; omega,ite_eq_left_iff.mpr (by simp)]
  split <;> norm_num

def matchCost (n x h : ℕ) (v : List Bool) (e : List ℤ) (j : ℕ) (u : List Bool) : ℝ :=
  if Candidate n x h v e j (width u) then 1 else 0

theorem atom_match (g : x ∈ active b n) (l : v.length=h) (k : ℕ) (e : List ℤ) :
    (∑ j ∈ lengths k h, 𝔼 u ∈ flips j, matchCost n x h v e j u) ≤ 256*(3/4:ℝ)^h := by
  by_cases r : ∃ j ∈ lengths k h, ∃ t, Candidate n x h v e j t
  · obtain ⟨j,hj,t,q⟩ := r
    have a := (mem_lengths.mp hj).1
    have s : 4 ≤ h := a ▸ readout_min j
    rw [sum_eq_single_of_mem j hj]
    · have m := atom_width j t
      rw [a] at m
      apply le_trans _ m
      apply expect_le_expect
      intro u _
      rw [matchCost]
      split
      · rename_i res
        rw [(res.exact g s l q).2,ite_eq_left_iff.mpr (by simp)]
      split <;> norm_num
    intro i _ ne
    have z (u : List Bool) : ¬Candidate n x h v e i (width u) :=
      fun p => ne (p.exact g s l q).1
    simp only [matchCost,z,↓reduceIte,expect_const_zero]
  push Not at r
  rw [sum_eq_zero]
  · positivity
  intro i hi
  simp only [matchCost,r i hi,↓reduceIte,expect_const_zero]

def cost (n x h : ℕ) (v : List Bool) (e : List ℤ) (j : ℕ) (u : List Bool) :=
  (1/4:ℝ)^h+matchCost n x h v e j u

theorem cost_nonneg (n x h : ℕ) (v : List Bool) (e : List ℤ) (j : ℕ) (u : List Bool) :
    0 ≤ cost n x h v e j u := by unfold cost matchCost; split <;> positivity

theorem cost_sum (g : x ∈ active b n) (l : v.length=h) (k : ℕ) (e : List ℤ) :
    (∑ j ∈ lengths k h, 𝔼 u ∈ flips j, cost n x h v e j u) ≤ 257*(3/4:ℝ)^h := by
  have c : #(lengths k h) ≤ 2^h := (card_filter_le _ _).trans_eq (card_range _)
  have p : (#(lengths k h):ℝ)*(1/4)^h ≤ (3/4:ℝ)^h := by
    apply (mul_le_mul_of_nonneg_right (by exact_mod_cast c :
      (#(lengths k h):ℝ) ≤ 2^h) (by positivity : (0:ℝ) ≤ (1/4:ℝ)^h)).trans
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  simp only [cost,expect_add_distrib,expect_const (has_flips _),sum_add_distrib,
    sum_const,nsmul_eq_mul]
  linarith only [atom_match g l k e,p]

end
end ConjectureLab.Collatz.LinearRoute
