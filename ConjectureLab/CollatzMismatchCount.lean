module

public import ConjectureLab.CollatzMismatchCarry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# No escaping orbit can use a third of a record in shorter symbols
-/

@[expose] public section
namespace ConjectureLab.Collatz.Mismatch

open Filter Finset LeadTrit Real Periods RecordSteps
open Palindrome (rank residue ones)

noncomputable section

variable {x y t d s i j k m n p q u v r w : ℕ}

def shorter (x p n : ℕ) := (range n).filter (fun i => symbol x i < p)

theorem count_weight (a : 0 < x) (h : Neighbor p u q v) (n : ℕ) :
    #(shorter x p n)*log 3 ≤ (p:ℝ)*∑ i ∈ range n, residue (symbol x i) := by
  have l : log 3 ≤ (p:ℝ)*gap q v := by
    linarith only [h.log_det,mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (good h.recd).le]
  rw [mul_sum]
  calc
    _ = ∑ _ ∈ shorter x p n, log 3 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ shorter x p n, (p:ℝ)*residue (symbol x i) := by
      apply sum_le_sum
      intro i hi
      have r : gap q v ≤ residue (symbol x i) :=
        h.shortest (mem_filter.mp hi).2 (Palindrome.residue_bounds (symbol_pos a i)).1
      exact l.trans (mul_le_mul_of_nonneg_left r (Nat.cast_nonneg _))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (Palindrome.residue_bounds (symbol_pos a i)).1.le

theorem count_carry (a : 0 < x) (h : Neighbor p u q v)
    (c : p ≤ 2*#(shorter x p n)) : Carry x n := by
  rw [carry_iff]
  apply le_of_mul_le_mul_left _ (by exact_mod_cast h.pos.trans h.short : (0:ℝ) < p)
  have w : (p:ℝ) ≤ 2*#(shorter x p n) := by exact_mod_cast c
  linarith only [count_weight a h n,
    mul_le_mul_of_nonneg_right w (log_nonneg (by norm_num : (1:ℝ)≤3))]

theorem count_escape (a : 0 < x) (f : InjectiveOrbit x)
    (h : Neighbor p u q v) (n : ℕ) : 3*#(shorter x p n) < p := by
  have c : ∑ i ∈ range n, residue (symbol x i) < 1/3 := by
    apply lt_of_le_of_lt _ (escape_bound a f n)
    exact sum_le_sum fun i _ => le_add_of_nonneg_left (phase_bounds (state_pos a _)).1
  have w := mul_lt_mul_of_pos_left c (by exact_mod_cast h.pos.trans h.short : (0:ℝ)<p)
  have l := mul_le_mul_of_nonneg_left CurveBounds.log_three.le
    (Nat.cast_nonneg (α:=ℝ) #(shorter x p n))
  exact_mod_cast (by linarith only [count_weight a h n,w,l] :
    (3:ℝ)*#(shorter x p n) < p)

end
end ConjectureLab.Collatz.Mismatch
