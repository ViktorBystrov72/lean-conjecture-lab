module

public import ConjectureLab.CollatzCoalescenceExamples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Nonnegative integer coefficients for a full turn of a cell count
-/

@[expose] public section
namespace ConjectureLab.Collatz.Coalescence

open Partners

open Census Finset Frontier

variable {n d t b : ℕ}

theorem period_dvd {i j : ℕ} (l : i ≤ j) : period i ∣ period j :=
  mul_dvd_mul_left _ (Nat.pow_dvd_pow 3 l)

/-- Moving by a common period makes the increment independent of the
prescribed ternary residue. The coefficients count actual cells. -/
theorem cell_stride (g : span n d ∣ t) (a k y : ℕ) :
    cell n a (k+t) d y = cell n a k d y +
      ∑ b ∈ range d, cell (n+b) 0 t (d-b) y * k.choose b := by
  have h : period (d-1) ∣ t :=
    dvd_trans (period_dvd (show d-1 ≤ n+d-1 by omega)) g
  have s : change t d y k =
      3^n * ∑ b ∈ range d, cell (n+b) 0 t (d-b) y * k.choose b := by
    rw [change,mul_sum]
    apply sum_congr rfl
    intro b v
    have l := mem_range.mp v
    have u : span (n+b) (d-b) ∣ t := by
      rw [span,add_assoc,Nat.add_sub_of_le l.le]
      exact g
    rw [← equal_cells (show 0 < d-b by omega) u 0 y,pow_add,mul_comm (3^n),
      mul_assoc,Nat.mul_div_cancel_left _ (by positivity),mul_assoc]
  have e : discrepancy n a (k+t) d y = discrepancy n a k d y := by
    obtain ⟨q,rfl⟩ := g
    exact discrepancy_add n a k d y q
  rw [discrepancy,discrepancy,stride h,s] at e
  push_cast at e
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^n)
  rw [mul_add]
  exact_mod_cast (show (3:ℤ)^n * cell n a (k+t) d y =
    3^n * (cell n a k d y:ℤ) + 3^n *
      ∑ b ∈ range d, (cell (n+b) 0 t (d-b) y:ℤ) * k.choose b by linarith only [e])

/-- The leading coefficient of the increment is one at every unit target. -/
theorem cell_top (l : b+1=d) {y : ℕ} (u : ¬3 ∣ y) (n : ℕ) :
    cell (n+b) 0 (span n d) (d-b) y = 1 := by
  rw [← l,show b+1-b=1 by omega,span,← add_assoc,Nat.add_sub_cancel,one_period_cell u]

end ConjectureLab.Collatz.Coalescence
