module

public import ConjectureLab.CollatzSpectrumLower
public import ConjectureLab.CollatzQueryOneOdd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact interpolation on each arithmetic progression of binary depths
-/

@[expose] public section
namespace ConjectureLab.Collatz.Spectrum

open Finset Filter Partners Frontier Savings
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


open Census

theorem stride_dvd (h : j ≤ D) : period (j-1) ∣ period (D-1) :=
  mul_dvd_mul_left _ (pow_dvd_pow _ (Nat.sub_le_sub_right h 1))

def interpolate (n B D r q : ℕ) : ℕ :=
  ∑ j ∈ range (D+1), ∑ w ∈ row n B j,
    extrapolate (period (D-1)) j w r q

/-- Exact at all binary depths, including those smaller than D. -/
theorem Bound.newton (h : Bound n B D) (r q : ℕ) :
    (pool n B (r+period (D-1)*q)).card = interpolate n B D r q := by
  rw [h.census,interpolate]
  refine sum_congr rfl fun j v => sum_congr rfl fun w _ => ?_
  exact evaluate (stride_dvd (Nat.le_of_lt_succ (mem_range.mp v))) r q w

theorem Bound.formula (h : Bound n B D) :
    ∀ᶠ k in atTop, count n B k =
      interpolate n B D (k%period (D-1)) (k/period (D-1)) := by
  filter_upwards [h.exact_count] with k f
  rw [f,← h.newton,Nat.mod_add_div]

/-- One full stride removes the dependence on the time residue. -/
def increment (n B D k : ℕ) : ℕ :=
  ∑ j ∈ range (D+1), ∑ w ∈ row n B j, change (period (D-1)) j w k

theorem Bound.step (h : Bound n B D) (k : ℕ) :
    (pool n B (k+period (D-1))).card = (pool n B k).card + increment n B D k := by
  rw [h.census,h.census,increment,← sum_add_distrib]
  refine sum_congr rfl fun j v => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun w _ => stride (stride_dvd (Nat.le_of_lt_succ (mem_range.mp v))) k w

end
end ConjectureLab.Collatz.Spectrum
