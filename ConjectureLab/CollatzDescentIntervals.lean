module

public import ConjectureLab.CollatzDescentActual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform counts on distant intervals

At every depth k, a full interval of length 2^k starting at
or above 2^k contains exactly the same number of starts with
no strict descent. A relative barrier gives a uniform bound
that is summable after normalization.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}

def window (k z : ℕ) (f : ℕ → ℝ) := ∑ x ∈ range (2^k), f (z+x)

def visits (c : ℝ) (k z : ℕ) := window k z fun x => mark c (relative k x)

theorem window_shift (k z : ℕ) (f : ℝ → ℝ) :
    window k z (fun x => f (low k x)) = sums k f := by
  induction z with
  | zero => simp [window,sums,total]
  | succ z ih =>
    let g (i : ℕ) := f (low k (z+i))
    have e := sum_range_succ' g (2^k)
    rw [sum_range_succ] at e
    have p : g (2^k) = g 0 := by
      unfold g
      rw [Nat.add_zero,Nat.add_comm z]
      exact congrArg f (by simpa using low_lift k z 1)
    rw [p] at e
    rw [← ih]
    unfold window
    simpa only [g,Nat.succ_add,Nat.add_succ] using (add_right_cancel e).symm

theorem mark_iff (h : 0 < x) : 1 ≤ relative k x ↔ Stays k x := by
  rw [relative,one_le_div (by positivity),Nat.cast_le,stays_valley]

theorem count_exact (b : 2^k ≤ z) : visits 1 k z = count k := by
  rw [visits,count,← window_shift k z]
  refine sum_congr rfl fun i _ => ?_
  have h := b.trans (Nat.le_add_right z i)
  have e := (mark_iff (k := k) ((Nat.two_pow_pos _).trans_le h)).trans (stays_iff h)
  simp only [mark,e]

theorem mark_square (a : 0 < c) (h : 2^k ≤ x) :
    c^2 * mark c (relative k x) ≤ 16/9 * (low k x)^2 := by
  rw [mark]
  split
  · rename_i l
    rw [mul_one]
    linarith only [pow_le_pow_left₀ a.le (l.trans (relative_bounds h).2) 2]
  rw [mul_zero]
  positivity

theorem visits_bound (p : 0 < c) (b : 2^k ≤ z) :
    visits c k z ≤ (16/9 / c^2) * mass 2 k := by
  have e : mass 2 k = window k z (fun x => (low k x)^2) := by
    rw [window_shift k z (fun m => m^2)]
    simp [sums,mass]
  rw [e,visits,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm _ (c^2),
    window,window,mul_sum,mul_sum]
  exact sum_le_sum fun i _ => mark_square p (b.trans (Nat.le_add_right _ _))

theorem visits_total (p : 0 < c) (z : ℕ → ℕ) (h : ∀ k, 2^k ≤ z k) :
    Summable (fun k => visits c k (z k) / rate^k) := by
  refine Summable.of_nonneg_of_le ?_ ?_
    ((critical_cost (critical_lt.trans (by norm_num : (1:ℝ)<2))).mul_left (16/9/c^2))
  · intro k
    apply div_nonneg _ (pow_nonneg rate_pos.le _)
    unfold visits window
    exact sum_nonneg fun _ _ => by simp only [mark]; split <;> norm_num
  intro k
  rw [cost,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (visits_bound p (h k)) (pow_nonneg rate_pos.le _)

end
end Descent
end ConjectureLab.Collatz
