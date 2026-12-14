module

public import ConjectureLab.CollatzInverseReject
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A generating series for the parity counts

At fixed odd count d, summing the number of t-bit words with
geometric time weights gives the normalization of the second
moment. The same calculation with a tilt controls the affine term.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace SlopeLaw
open Finset

noncomputable section

open InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

variable {q : ℝ}

def term (q : ℝ) (d t : ℕ) : ℝ := q^t * (t.choose d : ℝ)

def normal (q : ℝ) (d : ℕ) : ℝ := (q/(1-q))^d / (1-q)

theorem term_nonneg (hq : 0 ≤ q) (d t : ℕ) : 0 ≤ term q d t := by
  unfold term
  positivity

theorem pascal (q : ℝ) (d t : ℕ) :
    term q (d+1) (t+1) = q * (term q d t + term q (d+1) t) := by
  simp only [term,pow_succ,Nat.choose_succ_succ,Nat.cast_add]
  ring

theorem next_normal (hi : q < 1) (d : ℕ) :
    q * (normal q d + normal q (d+1)) = normal q (d+1) := by
  have p := sub_pos.mpr hi
  unfold normal
  rw [pow_succ]
  field_simp
  ring

theorem partial_bound (lo : 0 ≤ q) (hi : q < 1) (d n : ℕ) :
    ∑ t ∈ range n, term q d t ≤ normal q d := by
  induction n generalizing d with
  | zero =>
    simp only [range_zero,sum_empty]
    have := sub_pos.mpr hi
    unfold normal
    positivity
  | succ n ih =>
    cases d with
    | zero =>
      have h := (summable_geometric_of_lt_one lo hi).sum_le_tsum (range (n+1))
        (fun _ _ => pow_nonneg lo _)
      rw [tsum_geometric_of_lt_one lo hi] at h
      simpa [term,normal] using h
    | succ d =>
      rw [sum_range_succ']
      simp only [pascal,← mul_sum,sum_add_distrib,
        show term q (d+1) 0 = 0 by simp [term],add_zero]
      exact (mul_le_mul_of_nonneg_left (add_le_add (ih d) (ih (d+1))) lo).trans_eq
        (next_normal hi d)

theorem pascal_sum (lo : 0 ≤ q) (hi : q < 1) (d : ℕ) :
    HasSum (term q d) (normal q d) := by
  have s (i : ℕ) : Summable (term q i) :=
    summable_of_sum_range_le (term_nonneg lo i) (partial_bound lo hi i)
  induction d with
  | zero =>
    rw [show term q 0 = fun n => q^n by funext n; simp [term]]
    simpa [normal] using hasSum_geometric_of_lt_one lo hi
  | succ d ih =>
    have a := ((ih.add (s (d+1)).hasSum).mul_left q).tsum_eq
    have e := (s (d+1)).tsum_eq_zero_add
    simp only [← pascal] at a
    rw [show term q (d+1) 0 = 0 by simp [term],zero_add,a] at e
    have h : ∑' t, term q (d+1) t = normal q (d+1) := by
      apply mul_left_cancel₀ (sub_pos.mpr hi).ne'
      linarith only [e,next_normal hi d]
    exact h ▸ (s (d+1)).hasSum

end
end SlopeLaw
end ConjectureLab.Collatz
