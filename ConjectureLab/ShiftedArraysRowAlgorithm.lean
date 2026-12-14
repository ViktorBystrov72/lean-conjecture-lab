module

public import ConjectureLab.ShiftedArraysRamps
public import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-! # Falling factorial coefficients for A250351

After the two-counter transfer, partition the remaining positions into
singletons and pairs. Choosing distinct common values for the blocks gives
a falling factorial. This yields all coefficients from natural numbers.
-/

@[expose] public section
noncomputable section
namespace ConjectureLab.ShiftedArraysTable.Ramps
open Finset Polynomial

/-- In a partition of a+1 positions the first is alone or paired with one
of the other a positions. -/
def addBlock (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | a+1 => f a + a * f (a-1)

/-- Partitions of a positions into i nonempty blocks of size at most two. -/
def blocks : ℕ → ℕ → ℕ
  | 0, a => if a = 0 then 1 else 0
  | i+1, a => addBlock (blocks i) a

private def markBlock (f : ℕ → ℕ) (a : ℕ) :=
  a * f (a-1) + a.choose 2 * f (a-2)

private theorem twice_choose (a : ℕ) : a.choose 2 * 2 = a * (a-1) := by
  simpa using Nat.choose_succ_right_eq a 1

private theorem double_mark (f : ℕ → ℕ) (a : ℕ) :
    2 * markBlock f a = 2 * a * f (a-1) + a * (a-1) * f (a-2) := by
  unfold markBlock
  rw [← twice_choose]
  ring

private theorem mark_step (f : ℕ → ℕ) (a : ℕ) :
    markBlock (addBlock f) a = addBlock (markBlock f) a + addBlock (addBlock f) a := by
  match a with
  | 0 | 1 => simp [markBlock, addBlock, Nat.choose]
  | 2 | 3 =>
    simp [markBlock, addBlock, Nat.choose]
    ring
  | a+4 =>
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
    rw [double_mark, mul_add 2 (addBlock (markBlock f) _),
      show addBlock (markBlock f) (a+4) = markBlock f (a+3) + (a+3)*markBlock f (a+2) from rfl,
      mul_add 2 (markBlock f _), mul_left_comm 2 _ (markBlock f _), double_mark, double_mark]
    change 2 * (a+4) * (f (a+2) + (a+2) * f (a+1)) +
             (a+4) * (a+3) * (f (a+1) + (a+1) * f a) =
      (2 * (a+3) * f (a+2) + (a+3)*(a+2) * f (a+1) +
        (a+3) * (2 * (a+2) * f (a+1) + (a+2)*(a+1) * f a)) +
      2 * ((f (a+2) + (a+2) * f (a+1)) + (a+3) * (f (a+1) + (a+1) * f a))
    ring

/-- Marking one of the blocks amounts to first choosing a singleton or a pair. -/
theorem marked (i a : ℕ) :
    (i+1) * blocks (i+1) a =
      a * blocks i (a-1) + a.choose 2 * blocks i (a-2) := by
  change _ = markBlock (blocks i) a
  induction i generalizing a with
  | zero =>
    match a with
    | 0 | 1 | 2 => rfl
    | a+3 =>
      change 1 * (blocks 0 (a+2) + (a+2) * blocks 0 (a+1)) =
        (a+3) * blocks 0 (a+2) + (a+3).choose 2 * blocks 0 (a+1)
      simp [blocks]
  | succ i ih =>
    have e : markBlock (blocks i) = fun j => (i+1) * blocks (i+1) j :=
      funext fun j => (ih j).symm
    change (i+2) * addBlock (blocks (i+1)) a = markBlock (addBlock (blocks i)) a
    rw [mark_step, e]
    change _ = _ + addBlock (blocks (i+1)) a
    cases a <;> simp only [addBlock] <;> ring

private theorem too_many {a i : ℕ} (h : a < i) : blocks i a = 0 := by
  induction i generalizing a with
  | zero => omega
  | succ i ih =>
    cases a with
    | zero => rfl
    | succ a => rw [blocks, addBlock, ih (by omega), ih (by omega), mul_zero, add_zero]

private theorem next_falling (t i : ℕ) :
    (t+1).descFactorial (i+1) =
      t.descFactorial (i+1) + (i+1) * t.descFactorial i := by
  simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_succ_succ,
    Nat.factorial_succ]
  ring

private def evaluateBlocks (n t a : ℕ) :=
  ∑ i ∈ range (n+1), blocks i a * t.descFactorial i

private theorem shift_sum {a n : ℕ} (ha : a ≤ n) (t : ℕ) :
    evaluateBlocks n t a =
      (∑ i ∈ range (n+1), blocks (i+1) a * t.descFactorial (i+1)) + blocks 0 a := by
  have h : blocks (n+1) a = 0 := too_many (by omega)
  rw [sum_range_succ, h, zero_mul, add_zero, evaluateBlocks, sum_range_succ',
    Nat.descFactorial_zero, mul_one]

private theorem next_blocks {a n : ℕ} (ha : a ≤ n) (t : ℕ) :
    evaluateBlocks n (t+1) a = evaluateBlocks n t a +
      a * evaluateBlocks n t (a-1) + a.choose 2 * evaluateBlocks n t (a-2) := by
  rw [shift_sum ha, shift_sum ha t]
  have step (i : ℕ) : blocks (i+1) a * (t+1).descFactorial (i+1) =
      blocks (i+1) a * t.descFactorial (i+1) +
      a * (blocks i (a-1) * t.descFactorial i) +
      a.choose 2 * (blocks i (a-2) * t.descFactorial i) := by
    rw [next_falling, mul_add, ← mul_assoc _ (i+1), mul_comm _ (i+1), marked]
    ring
  simp_rw [step, sum_add_distrib, ← mul_sum]
  unfold evaluateBlocks
  ring

/-- Convert unrestricted common labels to a sum of falling factorials. -/
theorem common_falling (n t a : ℕ) (ha : a ≤ n) :
    common t a = ∑ i ∈ range (n+1), blocks i a * t.descFactorial i := by
  change _ = evaluateBlocks n t a
  induction t generalizing a with
  | zero =>
    rw [shift_sum ha]
    simp [common, blocks]
  | succ t ih =>
    rw [next_blocks ha, common]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.choose_zero_right,
      Nat.sub_zero, one_mul, Nat.choose_one_right]
    rw [ih _ ha, ih _ (by omega), ih _ (by omega)]

/-- Nonnegative coefficients in the shifted falling factorial basis. -/
def coefficient (n i : ℕ) := ∑ a ∈ range (n+1), boundary n a * blocks i a

theorem count_falling (n k : ℕ) (hk : n ≤ k+2) :
    count n k = ∑ i ∈ range (n+1), coefficient n i * (k+2-n).descFactorial i := by
  rw [count_boundary n k hk]
  simp only [coefficient, sum_mul, Nat.mul_assoc]
  conv => rhs; rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [common_falling n _ a (Nat.le_of_lt_succ (mem_range.mp ha)), mul_sum]

/-- The i-th falling factorial of X+2−n. -/
def falling (n : ℕ) : ℕ → ℤ[X]
  | 0 => 1
  | i+1 => (X + C (2 - (n : ℤ) - i)) * falling n i

private theorem eval_falling (n k i : ℕ) (hk : n ≤ k+2) :
    (falling n i).eval (k : ℤ) = ((k+2-n).descFactorial i : ℤ) := by
  induction i with
  | zero => simp [falling]
  | succ i ih =>
    rw [falling, eval_mul, eval_add, eval_X, eval_C, ih, Nat.descFactorial_succ, Nat.cast_mul]
    by_cases hi : i ≤ k+2-n
    · congr 1
      omega
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : k+2-n < i)]
    simp

private theorem degree_falling (n i : ℕ) : (falling n i).natDegree ≤ i := by
  induction i with
  | zero => simp [falling]
  | succ i ih =>
    rw [falling]
    apply natDegree_mul_le.trans
    rw [natDegree_X_add_C]
    omega

/-- The row polynomial obtained by the two-counter algorithm. -/
def polynomial (n : ℕ) : ℤ[X] :=
  ∑ i ∈ range (n+1), C (coefficient n i : ℤ) * falling n i

/-- Identity of integer polynomials, including all coefficients. -/
theorem row_eq (n : ℕ) : rowPolynomial n = polynomial n := by
  refine row_of_certificate (first := n) _ ?_ (by omega) ?_
  · refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    exact (natDegree_C_mul_le _ _).trans
      ((degree_falling n i).trans (Nat.le_of_lt_succ (mem_range.mp hi)))
  · intro j
    have hk : n ≤ n+j.val+2 := by omega
    rw [count_falling n _ hk, Nat.cast_sum, polynomial, eval_finsetSum]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.cast_mul, eval_mul, eval_C, eval_falling _ _ _ hk]

/-- Nested evaluation used to return coefficients in ordinary powers of X. -/
def horner (n : ℕ) : ℕ → ℕ → ℤ[X]
  | 0, i => C (coefficient n i : ℤ)
  | r+1, i => C (coefficient n i : ℤ) +
      (X + C (2 - (n : ℤ) - i)) * horner n r (i+1)

private theorem horner_mul (n r i : ℕ) :
    horner n r i * falling n i =
      ∑ j ∈ range (r+1), C (coefficient n (i+j) : ℤ) * falling n (i+j) := by
  induction r generalizing i with
  | zero => simp [horner]
  | succ r ih =>
    rw [horner, sum_range_succ']
    have step : (∑ j ∈ range (r+1),
        C (coefficient n (i+(j+1)) : ℤ) * falling n (i+(j+1))) =
        horner n r (i+1) * falling n (i+1) := by
      rw [ih]
      refine sum_congr rfl fun j _ => ?_
      rw [show i+(j+1) = i+1+j by omega]
    rw [step, show falling n (i+1) = (X + C (2 - (n : ℤ) - i)) * falling n i from rfl]
    simp only [Nat.add_zero]
    rw [add_mul, mul_assoc, mul_left_comm (X + _), add_comm]

theorem row_horner (n : ℕ) : rowPolynomial n = horner n n 0 := by
  rw [row_eq]
  simpa [polynomial, falling] using (horner_mul n n 0).symm

/-- The support restriction used in the implementation. -/
theorem support {a i : ℕ} (h : a < i ∨ 2*i < a) : blocks i a = 0 := by
  rcases h with h|h
  · exact too_many h
  induction i generalizing a with
  | zero => simp [blocks, show a ≠ 0 by omega]
  | succ i ih =>
    cases a with
    | zero => rfl
    | succ a => rw [blocks, addBlock, ih (by omega), ih (by omega), mul_zero, add_zero]

private theorem diagonal (i : ℕ) : blocks i i = 1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [blocks, addBlock, ih]
    cases i with
    | zero => simp
    | succ i => rw [too_many (by omega), mul_zero, add_zero]

private theorem lower_step (f : ℕ → ℕ → ℕ) (a : ℕ) :
    f (a+1) 0 + f (a+1) 1 + (f a 0 + f a 1) ≤ position (cut f) a 0 := by
  simp only [position, ite_true, add_zero, cut, sum_range_succ, range_zero, sum_empty, zero_add,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.sub_zero, one_mul,
    Nat.add_sub_cancel]
  have ht := Nat.le_mul_of_pos_left (f a 0 + f a 1 + f a 2) (show 0 < a+1 by omega)
  omega

private theorem lower_run (n a i : ℕ) :
    (n+2).choose i ≤ run (n+2) (fun j => if j = a+i then 1 else 0) a 0 := by
  induction n generalizing a i with
  | zero =>
    rw [run]
    refine le_trans ?_ (lower_step _ _)
    match i with
    | 0 | 1 | 2 => simp [run, position, Nat.choose]
    | i+3 => rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
  | succ n ih =>
    rw [run]
    refine le_trans ?_ (lower_step _ _)
    cases i with
    | zero =>
      have ht := ih a 0
      rw [Nat.choose_zero_right] at ht ⊢
      exact ht.trans ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _))
    | succ i =>
      rw [Nat.choose_succ_succ]
      have ht := ih (a+1) i
      rw [show a+1+i = a+(i+1) by omega] at ht
      exact Nat.add_le_add (ht.trans (Nat.le_add_right _ _))
        ((ih a (i+1)).trans (Nat.le_add_right _ _))

/-- At width n−2 each subset can be left open, filling the rest with
the distinct diagonal values. -/
theorem boundary_lower (n a : ℕ) (hn : 2 ≤ n) : n.choose a ≤ boundary n a := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa [boundary] using lower_run r 0 a

/-- Every shifted falling factorial occurs with strictly positive weight. -/
theorem coefficient_lower (n i : ℕ) (hn : 2 ≤ n) : n.choose i ≤ coefficient n i := by
  by_cases hi : i ≤ n
  · have ht : i ∈ range (n+1) := mem_range.mpr (Nat.lt_succ_of_le hi)
    refine le_trans ?_ (single_le_sum (f := fun a => boundary n a * blocks i a)
      (fun _ _ => Nat.zero_le _) ht)
    rw [diagonal, mul_one]
    exact boundary_lower n i hn
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  exact Nat.zero_le _

/-- Forward differences at the cutoff are the falling coefficients times
the corresponding factorial. -/
theorem forward_at (n r : ℕ) (hn : 2 ≤ n) :
    (fwdDiff 1)^[r] (fun k => (count n k : ℤ)) (n-2) =
      if r ≤ n then (coefficient n r : ℤ) * r.factorial else 0 := by
  have expand : (fun t : ℕ => (count n (t+(n-2)) : ℤ)) =
      ∑ i ∈ range (n+1), ((coefficient n i : ℤ) * i.factorial) •
        (fun t : ℕ => (t.choose i : ℤ)) := by
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [count_falling n _ (by omega), Nat.cast_sum, show t+(n-2)+2-n = t by omega]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, Nat.cast_mul, mul_assoc]
  have he := fwdDiff_iter_comp_add 1 (fun k => (count n k : ℤ)) (n-2) r 0
  rw [expand, zero_add, fwdDiff_iter_finsetSum, Finset.sum_apply] at he
  rw [← he]
  simp only [fwdDiff_iter_const_smul, Pi.smul_apply, fwdDiff_iter_choose_zero, smul_eq_mul]
  simp [mul_ite]

/-- Every forward difference through degree n is positive throughout the
polynomial range, with a simultaneous lower bound for all orders. -/
theorem forward_lower (n r k : ℕ) (hn : 2 ≤ n) (hk : n ≤ k+2) :
    (n.descFactorial r : ℤ) ≤ (fwdDiff 1)^[r] (fun j => (count n j : ℤ)) k := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show n-2 ≤ k by omega)
  clear hk
  induction t generalizing r with
  | zero =>
    rw [add_zero, forward_at n r hn]
    split
    · rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (coefficient_lower n r hn))
        (Nat.cast_nonneg _)
    next h => simp [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : n < r)]
  | succ t ih =>
    have h := ih (r+1)
    rw [Function.iterate_succ_apply', fwdDiff] at h
    have h0 : (0 : ℤ) ≤ (n.descFactorial (r+1) : ℤ) := by omega
    rw [← Nat.add_assoc]
    exact (ih r).trans (sub_nonneg.mp (h0.trans h))
end ConjectureLab.ShiftedArraysTable.Ramps
