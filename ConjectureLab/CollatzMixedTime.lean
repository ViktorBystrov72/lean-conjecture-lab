module

public import ConjectureLab.CollatzMixedFibers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A bounded exponential moment for excess time

The cost of short offsets at time t above a minimum c is at
most 3^(t-c). The geometric time weight leaves ratio 3/4.
The resulting bound is uniform in the prescribed odd count.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace MixedSlopes
open Finset

noncomputable section

open SlopeLaw InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

theorem bill_nonneg (d t c : ℕ) : 0 ≤ ticket d t * bill t c := by
  apply mul_nonneg (ticket_pos _ _).le
  unfold bill
  split <;> positivity

theorem bill_sum (d c : ℕ) :
    HasSum (fun t => ticket d t * bill t c) (3*3^d*(1/4:ℝ)^c) := by
  have z : ∑ t ∈ range c, ticket d t * bill t c = 0 :=
    sum_eq_zero fun i a => by simp [bill,not_le.mpr (mem_range.mp a)]
  rw [← hasSum_nat_add_iff' c,z,sub_zero]
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num)).mul_left (ticket d c)
  rw [show ticket d c * (1-3/4)⁻¹ = 3*3^d*(1/4:ℝ)^c by unfold ticket; ring] at h
  apply h.congr_fun
  intro i
  rw [bill,ite_eq_left (Nat.le_add_left _ _),Nat.add_sub_cancel,ticket,ticket,pow_add,
    show (3/4:ℝ) = 3*(1/4) by norm_num, mul_pow (3:ℝ) (1/4)]
  ring

theorem bills_le (pos : 0 < d) (n : ℕ) :
    (∑ t ∈ range n, ticket d t * ∑ y ∈ units d, bill t (cost d y)) ≤ 3 := by
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ y ∈ units d, 3*3^d*(1/4:ℝ)^cost d y := by
      apply sum_le_sum
      intro y _
      have h := bill_sum d (cost d y)
      rw [← h.tsum_eq]
      exact h.summable.sum_le_tsum _ (fun _ _ => bill_nonneg _ _ _)
    _ = 3*square d := by rw [← mul_sum,square_eq,prices,mul_assoc]
    _ ≤ _ := by linarith only [square_le pos]

theorem fees_bound (pos : 0 < d) (n : ℕ) :
    ∑ t ∈ range n, ticket d t * fees d t ≤ 16 := by
  have h := sum_le_sum (s := range n) (fun t _ =>
    mul_le_mul_of_nonneg_left (fees_le pos t) (ticket_pos d t).le)
  simp only [mul_add,sum_add_distrib] at h
  have a := budget_le d n
  unfold SlopeLaw.budget at a
  linarith only [h,a,bills_le pos n]

theorem fees_normalized (pos : 0 < d) (n : ℕ) :
    ∑ t ∈ range n, gain t d ^ 2 * fees d t ≤ 22*3^d := by
  have e (t : ℕ) : gain t d ^ 2 * fees d t =
      (4/3:ℝ)*3^d * (ticket d t * fees d t) := by
    rw [gain,ticket,div_pow,← pow_mul (2:ℝ) t,Nat.mul_comm t,pow_mul,one_div,inv_pow]
    norm_num
    ring
  simp_rw [e]
  rw [← mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (fees_bound pos n) (by positivity)) ?_
  linarith only [show (0:ℝ) < 3^d by positivity]

end
end MixedSlopes
end ConjectureLab.Collatz
