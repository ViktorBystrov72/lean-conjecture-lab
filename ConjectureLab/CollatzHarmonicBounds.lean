module

public import ConjectureLab.CollatzHarmonicEscape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Uniform upper bounds from a finite row

On starts below 2^d no new term can appear after depth d,
and every surviving term decreases. The remaining starts have
a summable geometric bound uniform in the later depth.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace OddMass
open Finset

noncomputable section

open SlopeLaw InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

theorem term_later (l : d ≤ n) (h : x < 2^d) : term n x ≤ term d x := by
  classical
  by_cases a : Active n x
  · obtain ⟨y,p⟩ := a
    have b := (p.leader.earlier l).active h
    rw [term,ite_eq_left (show Active n x from ⟨y,p⟩),term,ite_eq_left b]
    exact (weight_strict p.leader.pos).antitone l
  rw [term,ite_eq_right a]
  exact term_nonneg _ _

def prefixMass (d k : ℕ) : ℝ := ∑ x ∈ range (32^k), term d x

def error (k : ℕ) : ℝ := 1300*(243/256:ℝ)^k

theorem error_pos (k : ℕ) : 0 < error k := by unfold error; positivity

theorem error_zero : Tendsto error atTop (nhds 0) := by
  unfold error
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 243/256) (by norm_num)).const_mul 1300

theorem prefix_le (d k : ℕ) : prefixMass d k ≤ row d := by
  rw [row_eq]
  exact (term_sum d).sum_le_tsum _ fun _ _ => term_nonneg _ _

theorem row_le (d k : ℕ) : row d ≤ prefixMass d k + error k := by
  have b (m : ℕ) : ∑ x ∈ range m, term d (x+32^k) ≤ error k := by
    rw [show (∑ x ∈ range m, term d (x+32^k)) =
      ∑ x ∈ Ico (32^k) (m+32^k), term d x by
        rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel]
        simp only [Nat.add_comm]]
    exact (sum_le_sum (fun x _ => term_le d x)).trans
      (envelope_tail _ fun _ hx => (mem_Ico.mp hx).1)
  rw [row_eq,← (term_sum d).sum_add_tsum_nat_add (32^k)]
  exact add_le_add le_rfl (le_of_tendsto
    ((summable_nat_add_iff (32^k)).mpr (term_sum d)).hasSum.tendsto_sum_nat
    (Eventually.of_forall b))

theorem prefix_later (l : d ≤ n) (h : 5*k ≤ d) :
    prefixMass n k ≤ prefixMass d k := by
  apply sum_le_sum
  intro x hx
  have b : 32^k ≤ 2^d := by
    simpa only [pow_mul,show (2:ℕ)^5=32 by decide] using Nat.pow_le_pow_right (by decide : 0<2) h
  exact term_later l ((mem_range.mp hx).trans_le b)

theorem row_later (l : d ≤ n) (h : 5*k ≤ d) : row n ≤ row d + error k :=
  (row_le n k).trans (add_le_add ((prefix_later l h).trans (prefix_le d k)) le_rfl)

theorem limit_le (h : 5*k ≤ d) : massLimit ≤ row d + error k :=
  le_of_tendsto row_limit ((eventually_ge_atTop d).mono fun _ l => row_later l h)

end
end OddMass
end ConjectureLab.Collatz
