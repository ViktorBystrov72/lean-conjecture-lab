module

public import ConjectureLab.CollatzSpectrumDifference
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering the last row from finite differences alone
-/

@[expose] public section
namespace ConjectureLab.Collatz.Spectrum

open Finset Filter Partners Frontier Savings
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


theorem leading (n B D k : ℕ) :
    diff (increment n B (D+1)) D k = (row n B (D+1)).card := by
  rw [differences,sum_range_succ,Nat.add_sub_cancel]
  have e : (∑ j ∈ range (D+1), ∑ w ∈ row n B j, term (period D) j w D k) = 0 := by
    exact sum_eq_zero fun j v => sum_eq_zero fun w _ =>
      smaller (Nat.le_of_lt_succ (mem_range.mp v)) _ _ _
  rw [e,zero_add]
  exact (sum_congr rfl fun w hw =>
    last ((mem_row.mp hw).2.2 (Nat.succ_pos D)) D k).trans (by simp)

theorem diff_eq {f g : ℕ → ℕ} (a : ∀ k ≥ N, f k = g k) (D : ℕ) (u : N ≤ k) :
    diff f D k = diff g D k := by
  induction D generalizing k with
  | zero => exact a k u
  | succ D ih => rw [diff,diff,ih (by omega),ih u]

/-- Only D+1 consecutive pairs of finite counts are needed once
the common synchronization budget is reached. -/
theorem Bound.recover (h : Bound n B (D+1)) :
    ∀ᶠ k in atTop, diff (fun i => count n B (i+period D) - count n B i) D k =
      (row n B (D+1)).card := by
  obtain ⟨N,e⟩ := eventually_atTop.1 h.exact_count
  filter_upwards [eventually_ge_atTop N] with k u
  rw [← leading n B D k]
  refine diff_eq (N := N) (fun i hi => ?_) D u
  rw [e i hi,e _ (by omega)]
  have b := h.step i
  rw [Nat.add_sub_cancel] at b
  rw [b,Nat.add_sub_cancel_left]

theorem Bound.constant (h : Bound n B 0) (k : ℕ) :
    (pool n B k).card = (row n B 0).card := by
  simp [h.census,Census.zero_odd]

end
end ConjectureLab.Collatz.Spectrum
