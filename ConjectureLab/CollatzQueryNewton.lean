module

public import ConjectureLab.CollatzQueryStride
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Summing a binomial coefficient along an arithmetic progression

Count b choices from an initial row of length r and q more rows of
length h by the number i of additional rows used. The inner table
has no dependence on q.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

open Finset

variable {i b : ℕ}

def table (r h : ℕ) : ℕ → ℕ → ℕ
  | 0, b => r.choose b
  | i+1, b => ∑ a ∈ range b, table r h i a * h.choose (b-a)

theorem table_vanish (l : b < i) (r h : ℕ) : table r h i b = 0 := by
  induction i generalizing b with
  | zero => omega
  | succ i ih =>
    rw [table]
    refine sum_eq_zero fun a ha => ?_
    have := mem_range.mp ha
    rw [ih (show a < i by omega),zero_mul]

theorem choose_more (k h b : ℕ) : (k+h).choose b =
    k.choose b + ∑ a ∈ range b, k.choose a * h.choose (b-a) := by
  rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => k.choose i * h.choose j),sum_range_succ,Nat.sub_self,
    Nat.choose_zero_right,mul_one,add_comm]

theorem choose_rows (r h q b : ℕ) :
    (r+h*q).choose b = ∑ i ∈ range (q+1), q.choose i * table r h i b := by
  induction q generalizing b with
  | zero => simp [table]
  | succ q ih =>
    have e := Finset.sum_choose_succ_mul (fun i _ => table r h i b) q
    simp only [Nat.cast_id] at e
    rw [Nat.mul_succ,← add_assoc,choose_more,e,ih]
    apply congrArg (_ + ·)
    simp only [table,mul_sum]
    rw [sum_comm (s := range (q+1))]
    apply sum_congr rfl
    intro a _
    rw [ih a,sum_mul]
    exact sum_congr rfl fun i _ => mul_assoc _ _ _

theorem choose_table (r h q b : ℕ) :
    (r+h*q).choose b = ∑ i ∈ range (b+1), q.choose i * table r h i b := by
  rw [choose_rows]
  rcases le_total q b with l|l
  · apply sum_subset (range_mono (Nat.succ_le_succ l))
    intro i _ hi
    rw [Nat.choose_eq_zero_of_lt (show q < i by simp at hi; omega),zero_mul]
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ l))
  intro i _ hi
  rw [table_vanish (show b < i by simp at hi; omega),mul_zero]

theorem staircase (q i : ℕ) : ∑ j ∈ range q, j.choose i = q.choose (i+1) := by
  induction q with
  | zero => simp
  | succ q ih => rw [sum_range_succ,ih,Nat.choose_succ_succ',add_comm]

theorem row_sum (r h q b : ℕ) :
    ∑ j ∈ range q, (r+h*j).choose b =
      ∑ i ∈ range (b+1), q.choose (i+1) * table r h i b := by
  simp_rw [choose_table r h _ b]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [← sum_mul,staircase]

end ConjectureLab.Collatz.Census
