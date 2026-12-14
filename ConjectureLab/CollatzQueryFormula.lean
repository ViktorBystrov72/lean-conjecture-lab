module

public import ConjectureLab.CollatzQueryNewton
import Mathlib.Tactic.Linarith

/-!
# Closed count formula at fixed odd count

For k = r + h*q the only dependence on q is through d binomial
coefficients. The time arguments on the right are at most h.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

open Finset Frontier

variable {d k h n y : ℕ}

def extrapolate (h d y r q : ℕ) :=
  size r d y + ∑ b ∈ range d,
    size h (d-b) y / 3^b * ∑ i ∈ range (b+1), q.choose (i+1) * table r h i b

theorem evaluate (t : period (d-1) ∣ h) (r q y : ℕ) :
    size (r+h*q) d y = extrapolate h d y r q := by
  rw [progression t,extrapolate]
  apply congrArg (size r d y + ·)
  unfold change
  rw [sum_comm]
  exact sum_congr rfl fun b _ => by rw [← mul_sum,row_sum]

theorem formula (k d y : ℕ) :
    let h := period (d-1)
    size k d y = extrapolate h d y (k%h) (k/h) := by
  dsimp only
  conv_lhs => rw [← Nat.mod_add_div k (period (d-1))]
  exact evaluate (dvd_refl _) _ _ _

theorem clock_formula (k d : ℕ) :
    let h := period (d-1)
    (fibre k d 4).card = extrapolate h d 4 (k%h) (k/h) := formula k d 4

theorem not_enough_time (l : k < d) (y : ℕ) : size k d y = 0 := by
  rw [size,card_eq_zero]
  exact eq_empty_of_forall_notMem fun x h =>
    l.not_ge ((mem.mp h).2.symm.trans_le (oddSteps_le _ _))

/-- A whole interval of exact equalities, including time zero. -/
theorem uniform_window (l : k%span n d < d) (a y : ℕ) :
    3^n * cell n a k d y = size k d y := by
  have h := discrepancy_mod n a k d y
  rw [discrepancy,discrepancy,cell_empty (not_enough_time l y),not_enough_time l,
    Nat.cast_zero,mul_zero,sub_zero,sub_eq_zero] at h
  exact_mod_cast h

theorem cell_formula (n a k d y : ℕ) :
    let r := k%span n d
    3^n * cell n a k d y + size r d y = size k d y + 3^n * cell n a r d y := by
  have h := discrepancy_mod n a k d y
  unfold discrepancy at h
  dsimp only
  exact_mod_cast (show (3:ℤ)^n * cell n a k d y + size (k%span n d) d y =
    size k d y + (3:ℤ)^n * cell n a (k%span n d) d y by linarith only [h])

end ConjectureLab.Collatz.Census
