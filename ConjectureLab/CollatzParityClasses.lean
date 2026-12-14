module

public import ConjectureLab.CollatzDefectCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The exact number of binary blocks with a given odd count

The two extensions of a low binary block have opposite final
parities. This yields Pascal's recurrence for the number of possible
codes of a small error.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Frontier
open Finset

noncomputable section

open Partners

variable {n h k t d : ℕ}

private def mark (t d x : ℕ) := if oddSteps t x = d then (1:ℕ) else 0

private theorem extend (t d x : ℕ) :
    mark (t+1) d x + mark (t+1) d (2^t+x) =
      mark t d x + (if oddSteps t x + 1 = d then 1 else 0) := by
  have h : 3 ^ oddSteps t x % 2 = 1 := by rw [Nat.pow_mod]; simp
  unfold mark
  rw [oddSteps_add t 1,oddSteps_add t 1,← Nat.mul_one (2^t),
    oddSteps_affine,orbit_shortcut_affine,Nat.mul_one (3^_)]
  simp only [oddSteps,Nat.zero_add]
  split_ifs <;> omega

private theorem marks (t d : ℕ) :
    ∑ x ∈ range (2^t), mark t d x = Nat.choose t d := by
  induction t generalizing d with
  | zero => cases d <;> simp [mark,oddSteps]
  | succ t ih =>
    rw [pow_succ, Nat.mul_two, sum_range_add, ← sum_add_distrib]
    simp_rw [extend]
    rw [sum_add_distrib,ih]
    cases d with
    | zero => simp
    | succ d =>
      simp only [Nat.add_right_cancel_iff]
      change t.choose (d+1) + ∑ x ∈ range (2^t), mark t d x = _
      rw [ih,Nat.choose_succ_succ,add_comm]

theorem parity_classes (t d : ℕ) :
    ((range (2^t)).filter fun r => oddSteps t r = d).card = t.choose d := by
  rw [← marks]
  simp only [mark,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]

theorem binomial_bound (pn : 0 < n) (s : Finset ℕ)
    (len : ∀ i ∈ s, i < period h)
    (low : ∀ i ∈ s, defect (h+1) (2^(k+i)*n) < 2^t) :
    s.card ≤ t.choose (h+1) := by
  rw [← parity_classes]
  exact binary_bound pn s len low

theorem tilt_bound (t d a b : ℕ) :
    t.choose d * a^d * b^(t-d) ≤ (a+b)^t := by
  by_cases h : d ≤ t
  · rw [add_pow]
    have le := Finset.single_le_sum (f := fun j => a^j * b^(t-j) * t.choose j)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le h))
    rw [mul_comm _ (t.choose d), ← mul_assoc (t.choose d)] at le
    exact le
  · rw [Nat.choose_eq_zero_of_lt (by omega),zero_mul,zero_mul]
    exact Nat.zero_le _


/-- The tilt 25 to 16 gives a convenient rational loss per group
of 25 odd inputs. -/
theorem tilt_41 (j : ℕ) :
    25^j * (41*j).choose (25*j) ≤ 24^j * 3^(25*j) := by
  have b := tilt_bound (41*j) (25*j) 25 16
  rw [show 41*j-25*j=16*j by omega,show 25+16=(41:ℕ) by decide,
    pow_mul 25,pow_mul 16,pow_mul 41,mul_assoc,← mul_pow] at b
  have e := Nat.pow_le_pow_left
    (show 25*41^41 ≤ 24*3^25*(25^25*16^16) by decide) j
  rw [mul_pow 25,mul_pow (24*_),mul_pow 24,← pow_mul 3] at e
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 25^25*16^16)
    : 0 < (25^25*16^16)^j)
  rw [mul_assoc (25^j)]
  exact (Nat.mul_le_mul_left _ b).trans e

end
end Frontier
end ConjectureLab.Collatz
