module

public import ConjectureLab.CollatzDescentSpeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Necessary conditions at fixed time or fixed cutoff

A surviving start in the requested interval prevents success
regardless of the cutoffs. Even with unlimited time, any finite
set of untested blocks gives a further obstruction.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M : ℕ} {S : Finset ℕ}

theorem waiting_cost (a : 1 < x) (e : Stays t x) (k n : ℕ) :
    1 / (4:ℝ)^(Nat.log 2 x) ≤ score k n t := by
  let j := Nat.log 2 x
  rcases le_or_gt k j with h|h
  · exact (untested_lower j).trans (block_floor h n t)
  rcases le_or_gt n j with u|u
  · exact le_trans ((one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) u)).trans (envelope_lower n))
      (le_add_of_nonneg_left (sum_nonneg fun i _ => band_nonneg _ _ _))
  have p : 2^j ≤ x := Nat.pow_log_le_self _ (by omega)
  have b : x < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at b
  have w : x - 2^j ∈ survivors t j := by
    rw [survivor_iff,Nat.add_sub_of_le p]
    exact ⟨by omega,a,e⟩
  have g : 1 ≤ (survivors t j).card := card_pos.mpr ⟨_,w⟩
  have l : 1 / (4:ℝ)^j ≤ band k t j := by
    rw [band,ite_eq_left h,tested]
    exact div_le_div_of_nonneg_right (by exact_mod_cast g) (by positivity)
  exact l.trans ((single_le_sum (fun i _ => band_nonneg k t i) (mem_range.mpr u)).trans
    (le_add_of_nonneg_right (envelope_pos _).le))

theorem score_stops (h : score k n t < 1/(4:ℝ)^b) (a : 1 < x) (p : x < 2^(b+1)) :
    ∃ i ≤ t, orbit shortcut i x < x := by
  by_contra! e
  have g := Nat.pow_log_le_self 2 (by omega : x ≠ 0)
  have l := Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (g.trans_lt p))
  exact h.not_ge ((one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) l)).trans (waiting_cost a e k n))

theorem untested_subset (h : k ≤ n) (t : ℕ) (l : ∀ j ∈ S, k ≤ j) :
    ∑ j ∈ S, untested j ≤ score k n t := by
  let u := n + S.sup id + 1
  have b : S ⊆ range u := fun j a => mem_range.mpr (by
    have e : j ≤ S.sup id := Finset.le_sup (f := id) a
    unfold u
    omega)
  have z : ∑ j ∈ S, untested j = ∑ j ∈ S, band k t j :=
    sum_congr rfl fun j a => (ite_eq_right (not_lt.mpr (l j a))).symm
  rw [z]
  exact (sum_le_sum_of_subset_of_nonneg b (fun i _ _ => band_nonneg k t i)).trans
    ((le_add_of_nonneg_right (envelope_pos u).le).trans (score_bound h (by unfold u; omega) t))

end
end Descent
end ConjectureLab.Collatz
