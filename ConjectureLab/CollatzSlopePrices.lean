module

public import ConjectureLab.CollatzSlopeBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A geometric transform of shortest times

A residue of cost c appears for all times t at least c.
Summing with geometric weights turns occupancy into a finite
sum over the unit residues of one ternary period.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace SlopeLaw
open Finset

noncomputable section

open InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

variable {q : ℝ}

def prices (q : ℝ) (d : ℕ) : ℝ := ∑ y ∈ units d, q^cost d y

theorem geometric_tail (lo : 0 ≤ q) (hi : q < 1) (k : ℕ) :
    HasSum (fun t => if k ≤ t then q^t else 0) (q^k/(1-q)) := by
  apply (hasSum_nat_add_iff' k).mp
  have z : ∑ t ∈ range k, (if k ≤ t then q^t else 0) = 0 :=
    sum_eq_zero fun i l => by simp [not_le.mpr (mem_range.mp l)]
  rw [z,sub_zero]
  simpa [pow_add,div_eq_mul_inv,mul_comm] using
    (hasSum_geometric_of_lt_one lo hi).mul_right (q^k)

theorem hit_sum (lo : 0 ≤ q) (hi : q < 1) (d : ℕ) :
    HasSum (fun t => q^t * ((hits d t).card : ℝ)) (prices q d/(1-q)) := by
  classical
  have a := hasSum_sum (s := units d)
    (f := fun y t => if cost d y ≤ t then q^t else 0)
    (a := fun y => q^cost d y/(1-q))
    (fun y _ => geometric_tail lo hi (cost d y))
  simpa only [← sum_filter,hits,prices,sum_const,nsmul_eq_mul,div_eq_mul_inv,← sum_mul,
    mul_comm _ (q^_)] using a

theorem prices_le (lo : 0 ≤ q) (hi : q < 1) (pos : 0 < d) :
    prices q d ≤ (q/(1-q))^d := by
  apply (div_le_div_iff_of_pos_right (sub_pos.mpr hi)).mp
  apply hasSum_le _ (hit_sum lo hi d) (pascal_sum lo hi d)
  exact fun t => mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (hits_le pos t)) (pow_nonneg lo _)

def square (d : ℕ) : ℝ := (∑ y ∈ units d, (best y d)^2) / 3^d

theorem square_eq (d : ℕ) : square d = 3^d * prices (1/4) d := by
  rw [square,prices,mul_sum,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro y _
  rw [best,gain,div_pow,← pow_mul (2:ℝ) (cost d y),Nat.mul_comm (cost d y),pow_mul,one_div,inv_pow]
  norm_num
  field_simp

theorem square_le (pos : 0 < d) : square d ≤ 1 := by
  rw [square_eq]
  apply (mul_le_mul_of_nonneg_left (prices_le (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num) pos) (by positivity : (0:ℝ) ≤ 3^d)).trans
  rw [← mul_pow]
  norm_num

def ticket (d t : ℕ) : ℝ := (3/4:ℝ)*3^d*(1/4:ℝ)^t

theorem ticket_pos (d t : ℕ) : 0 < ticket d t := by unfold ticket; positivity

theorem tickets (d : ℕ) : HasSum (fun t => ticket d t * (t.choose d : ℝ)) 1 := by
  have h := (pascal_sum (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) d).mul_left (3/4*3^d)
  rw [normal,show (1/4:ℝ)/(1-1/4) = 1/3 by norm_num,one_div (3:ℝ),inv_pow] at h
  rw [show (3/4:ℝ)*3^d*((3^d)⁻¹/(1-1/4)) = 1 by field_simp; ring] at h
  simpa only [ticket,term,mul_assoc] using h

theorem hit_tickets (d : ℕ) :
    HasSum (fun t => ticket d t * ((hits d t).card : ℝ)) (square d) := by
  have h := (hit_sum (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) d).mul_left (3/4*3^d)
  rw [show (3/4:ℝ)*3^d*(prices (1/4) d/(1-1/4)) = square d by rw [square_eq]; ring] at h
  simpa only [ticket,mul_assoc] using h

end
end SlopeLaw
end ConjectureLab.Collatz
