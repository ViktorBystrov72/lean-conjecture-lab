module

public import ConjectureLab.CollatzSparseLiftBlocks
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer moments for the number of successful blocks

A failed block contributes a factor of two. A successful block
contributes a factor of one. Summing the weights one block at
a time bounds the number of widths with few witnesses.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts

open Frontier Finset

noncomputable section

variable {n m a b c x y z k h i j u v s t r d q w : ℕ}

open scoped Classical

/-- The number of successful blocks, starting at level s. -/
def successes (k d t : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | q+1, s, n => wins k d t s n + successes k d t q (s+(d+t)) n

def factor (d t : ℕ) := 2*3^(d+t)-t*3^(t-1)

theorem successes_le (q s n d : ℕ) (fit : 3^(t-1) ≤ 2^(k+2)) :
    successes k d t q s n ≤ q := by
  induction q generalizing s with
  | zero => rfl
  | succ q ih =>
    rw [successes]
    have a := wins_le n s d fit
    have b := ih (s+(d+t))
    omega

theorem dual_wins (n s : ℕ) (gap : 2^(k+4) < 3^d) (fit : 3^(t-1) ≤ 2^(k+2)) :
    samples n s (d+t) (fun m => 2-wins k d t s m) ≤ factor d t := by
  have eq : samples n s (d+t) (fun m => 2-wins k d t s m) +
      samples n s (d+t) (wins k d t s) = 2*3^(d+t) := by
    unfold samples
    rw [← sum_add_distrib]
    calc
      _ = ∑ _i ∈ range (3^(d+t)), 2 := by
        apply sum_congr rfl
        intro i _
        exact Nat.sub_add_cancel ((wins_le _ _ _ fit).trans (by decide))
      _ = _ := by simp [mul_comm]
  unfold factor
  have v := samples_wins n s t gap
  omega

theorem scale_weights (q s m d : ℕ) (fit : 3^(t-1) ≤ 2^(k+2)) :
    samples m (s+(d+t)) ((d+t)*q) (fun u => 2^(q+1-successes k d t (q+1) s u)) =
      (2-wins k d t s m)*samples m (s+(d+t)) ((d+t)*q)
        (fun u => 2^(q-successes k d t q (s+(d+t)) u)) := by
  unfold samples
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  have eq (w b : ℕ) (one : w ≤ 1) (short : b ≤ q) :
      (2:ℕ)^(q+1-(w+b))=(2-w)*2^(q-b) := by
    rcases Nat.eq_zero_or_pos w with rfl|p
    · rw [show q+1-(0+b)=q-b+1 by omega,pow_succ',Nat.sub_zero]
    rw [show w=1 by omega,show q+1-(1+b)=q-b by omega]
    simp
  simp only [successes,wins_shift]
  exact eq _ _ (wins_le _ _ _ fit) (successes_le _ _ _ _ fit)

theorem weighted (q n s : ℕ) (gap : 2^(k+4) < 3^d) (fit : 3^(t-1) ≤ 2^(k+2)) :
    samples n s ((d+t)*q) (fun m => 2^(q-successes k d t q s m)) ≤ (factor d t)^q := by
  induction q generalizing n s with
  | zero => simp [samples,successes]
  | succ q ih =>
    rw [Nat.mul_succ,add_comm ((d+t)*q),samples_split,pow_succ']
    calc
      _ ≤ samples n s (d+t) (fun m => (2-wins k d t s m)*(factor d t)^q) := by
        apply samples_mono
        intro m
        rw [scale_weights q s m d fit]
        exact Nat.mul_le_mul_left _ (ih m (s+(d+t)))
      _ = samples n s (d+t) (fun m => 2-wins k d t s m)*(factor d t)^q := by
        unfold samples
        rw [sum_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (dual_wins n s gap fit)

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts
