module

public import ConjectureLab.CollatzQueryUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Relative error in the number of paths to an individual target

Passing from the unit normalization to all sources costs at most
two copies of the preceding degree of the weighted recurrence.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

noncomputable section

variable {d k m y : ℕ} {r : ℝ}

theorem last_parent (k d y : ℕ) :
    |raw k d y - mixed k 0 (d+1) y| ≤ 2*mixed k 0 d y := by
  induction k generalizing d y with
  | zero => simp [raw_zero,mixed_pascal,baseRow]; split <;> norm_num
  | succ k ih =>
    by_cases a : 3 ∣ y
    · simp [mixed_null a,raw,multiple a]
    cases d with
    | zero =>
      rw [edge_identity a,mixed_base,baseRow,ite_eq_right a,mul_one,abs_le]
      constructor <;> linarith only [edge_range y,edge_range (2^(k+1)*y)]
    | succ d =>
      rw [raw_next,mixed_next,mixed_next k d,add_sub_add_comm,two_mul]
      refine (abs_add_le _ _).trans ?_
      rw [← two_mul,mul_add]
      refine add_le_add (ih _ _) ?_
      unfold oddRow
      split
      · rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),mul_left_comm]
        exact mul_le_mul_of_nonneg_left (ih _ _) (by norm_num)
      simp

/-- Ratio to the mean on the units at positive degree. -/
def relative (k d y : ℕ) : ℝ := 2*3^(d-1)*(size k d y:ℝ) / k.choose d

theorem count_error (h : Ratio k d r) (small : errorBound k m r ≤ 1)
    (p : 0 < d) (u : ¬3 ∣ y) :
    |relative k d y - 1| ≤ errorBound k m r + 4*r := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have l := h.lower (show d ≤ d+1 by omega)
  have b := mixed_error h small u
  have c := mixed_le l small (j := k) (n := 0) le_rfl y
  have t := (last_parent k d y).trans (mul_le_mul_of_nonneg_left c (by norm_num))
  have q : (0:ℝ) < k.choose (d+1) := by exact_mod_cast Nat.choose_pos h.le
  rw [relative,Nat.succ_sub_one,← raw,div_sub_one q.ne',abs_div,abs_of_pos q,div_le_iff₀ q]
  refine (abs_sub_le _ (mixed k 0 (d+1) y) _).trans ?_
  refine (add_le_add t b).trans ?_
  linarith only [h.prev]

end
end ConjectureLab.Collatz.Census
