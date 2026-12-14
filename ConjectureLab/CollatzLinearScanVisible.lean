module

public import ConjectureLab.CollatzLinearScanWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The odd vertices charged above the threshold

Distinct odd vertices of a cycle still give distinct
targets. After removing the small entries, the entire loss
is at most the odd count times the threshold.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace LinearScan

noncomputable section

open Finset Filter Partners Periods CycleRows OddMass Real

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M H : ℕ} {S : Finset ℕ}
variable {δ K : ℝ}
variable {P m : ℕ}

open InverseMass

theorem visible_sum (pd : 0 < d) (l : k ≤ d)
    (hyp : ∀ x ∈ S, x ∈ periodicPoints ∧ x%2≠0 ∧ 1/(2:ℝ)^k < weight d x) :
    ∑ x ∈ S, weight d x ≤ Occupancy.amount d k := by
  classical
  have chooseY (x : ℕ) (hx : x ∈ S) :
      ∃ y ∈ block d, (∃ t, Path t d x y) ∧ weight d x ≤ best y d / y := by
    have a := hyp x hx
    have px : 0 < x := by have := a.2.1; omega
    have b : x < 2^k := by
      by_contra! e
      exact a.2.2.not_ge ((weight_le px d).trans
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast e)))
    exact charge_to_block pd px (b.trans_le (Nat.pow_le_pow_right (by decide) l))
  choose! Y h using chooseY
  rw [Occupancy.scan_target l]
  apply sum_le_sum_of_injOn Y
  · intro x hx z hz e
    obtain ⟨t,a⟩ := (h x hx).2.1
    obtain ⟨r,b⟩ := (h z hz).2.1
    rw [e] at a
    exact odd_arrival (hyp _ hx).1 (hyp _ hz).1 (hyp _ hx).2.1 (hyp _ hz).2.1 a b
  · exact image_subset_iff.mpr fun x hx => mem_filter.mpr
      ⟨(h _ hx).1,(hyp x hx).2.2.trans_le (h _ hx).2.2⟩
  · exact fun _ hx => (h _ hx).2.2
  · exact fun y _ _ => div_nonneg (best_pos y d).le (by positivity)

theorem load_bound (h : Lap n P) (pd : 0 < d) (l : k ≤ d) :
    load n P d ≤ Occupancy.amount d k + (oddSteps P n:ℝ)/2^k := by
  classical
  let a (x : ℕ) := 1/(2:ℝ)^k < weight d x
  rw [load,← sum_filter_add_sum_filter_not _ a]
  refine add_le_add (visible_sum pd l ?_) ?_
  · intro x hx
    obtain ⟨o,e⟩ := mem_filter.mp hx
    obtain ⟨z,g⟩ := mem_filter.mp o
    exact ⟨h.sub z,g,e⟩
  let s := (odds n P).filter fun x => ¬ a x
  have b := (card_le_card (filter_subset (fun x => ¬ a x) (odds n P))).trans_eq (odds_card h)
  calc
    _ ≤ ∑ _x ∈ s, 1/(2:ℝ)^k := sum_le_sum fun x hx => le_of_not_gt (mem_filter.mp hx).2
    _ = (s.card:ℝ)/2^k := by simp [div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast b) (by positivity)

end
end LinearScan
end ConjectureLab.Collatz
