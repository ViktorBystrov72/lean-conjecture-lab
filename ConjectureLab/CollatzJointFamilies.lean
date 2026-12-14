module

public import ConjectureLab.CollatzJointLap
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# One logarithmic bound for all disjoint positive cycles
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Joint

noncomputable section

open Finset Filter Savings InverseMass Real ResidueBounds

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

open Periods

variable {ι : Type*} {I : Finset ι} {X P : ι → ℕ}

/-- A marked vertex and the least shortcut period for each cycle. -/
structure Family (I : Finset ι) (X P : ι → ℕ) : Prop where
  lap : ∀ i ∈ I, Lap (X i) (P i)
  sep : (↑I : Set ι).PairwiseDisjoint (fun i => vertices (X i) (P i))

def allVertices (I : Finset ι) (X P : ι → ℕ) :=
  I.biUnion fun i => vertices (X i) (P i)

def totalOdd (I : Finset ι) (X P : ι → ℕ) :=
  ∑ i ∈ I, oddSteps (P i) (X i)

def premium (x : ℕ) := if x=1 then gap 2 1 else 0

theorem premium_sum (S : Finset ℕ) :
    ∑ x ∈ S, premium x = if 1 ∈ S then gap 2 1 else 0 := by
  simp [premium]

theorem trivial_gap : 0 < gap 2 1 := by
  rw [gap]
  norm_num
  linarith only [log_two_gt_d9,log_three_lt_d9]

theorem lap_bound (l : Lap x p) :
    gap p (oddSteps p x) ≤ ∑ y ∈ vertices x p, (tax y + premium y) := by
  rw [sum_add_distrib,premium_sum]
  split
  · rename_i h
    obtain ⟨a,b⟩ := short_lap l h
    rw [b,a]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => tax_nonneg _)
  rename_i m
  rw [add_zero]
  exact lap_tax l m

theorem gap_total (I : Finset ι) (X P : ι → ℕ) :
    gap (∑ i ∈ I, P i) (totalOdd I X P) =
      ∑ i ∈ I, gap (P i) (oddSteps (P i) (X i)) := by
  simp only [gap,totalOdd,Nat.cast_sum,sum_sub_distrib,sum_mul]

theorem Family.nonneg (f : Family I X P) : 0 ≤ gap (∑ i ∈ I, P i) (totalOdd I X P) := by
  rw [gap_total]
  exact sum_nonneg fun i h => (f.lap i h).positive.le

theorem Family.charge (f : Family I X P) :
    gap (∑ i ∈ I, P i) (totalOdd I X P) ≤
      (∑ x ∈ allVertices I X P, tax x) + if 1 ∈ allVertices I X P then gap 2 1 else 0 := by
  rw [gap_total,← premium_sum,← sum_add_distrib,allVertices,sum_biUnion f.sep]
  exact sum_le_sum fun i h => lap_bound (f.lap i h)

theorem Family.without_one (f : Family I X P) (m : 1 ∉ allVertices I X P) :
    gap (∑ i ∈ I, P i) (totalOdd I X P) ≤ ∑ x ∈ allVertices I X P, tax x := by
  simpa only [ite_eq_right m,add_zero] using f.charge

theorem Family.tight (f : Family I X P) (m : 1 ∉ allVertices I X P) :
    gap (∑ i ∈ I, P i) (totalOdd I X P) ≤ 38853/100000 :=
  (f.without_one m).trans (tax_sum _)

theorem Family.bound (f : Family I X P) :
    gap (∑ i ∈ I, P i) (totalOdd I X P) < log 2 := by
  apply f.charge.trans_lt
  have w : (if 1 ∈ allVertices I X P then gap 2 1 else 0) ≤ gap 2 1 := by
    split
    · exact le_rfl
    exact trivial_gap.le
  apply (add_le_add (tax_sum _) w).trans_lt
  rw [gap]
  push_cast
  linarith only [log_margin]

end
end Joint
end ConjectureLab.Collatz
