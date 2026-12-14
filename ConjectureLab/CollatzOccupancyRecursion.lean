module

public import ConjectureLab.CollatzOccupancyKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A convolution bound on the normalized capacity

Each contracted image has already consumed some time but
the width loss restores the hypothesis on the remaining time.
The normalized regular contribution is summable separately.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Occupancy

noncomputable section

open Finset Filter Descent Real

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M H : ℕ} {S : Finset ℕ}
variable {δ K : ℝ}

def density (k : ℕ) := normal k * capacity k

theorem density_nonneg (k : ℕ) : 0 ≤ density k :=
  mul_nonneg (normal_pos k).le (by positivity)

theorem normal_loss (h : j ≤ k) :
    normal k * (3*(3/2:ℝ)^j) ≤ kernel j * normal (k-j) := by
  rw [normal,normal,kernel,ratio,div_pow (3/2:ℝ) rate j]
  have p := rate_pos
  have z : rate^k = rate^j * rate^(k-j) := by rw [← pow_add,Nat.add_sub_of_le h]
  rw [z]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (weight_shift h)
    (by positivity : 0 ≤ (3:ℝ)^j),weight_shift h]

theorem recurrence (hn : 3 ≤ n) (k : ℕ) :
    density k ≤ term k / (barrier n)^above +
      ∑ j ∈ losses n k, kernel j * density (k-j) := by
  classical
  obtain ⟨B,H,S,t,a,h,b⟩ := capacity_attained k
  rw [density,← b]
  refine (mul_le_mul_of_nonneg_left (count_cover S n k) (normal_pos _).le).trans ?_
  rw [mul_add,mul_sum]
  refine add_le_add (regular_card (barrier_pos _) (a.subset (filter_subset _ _))
    (fun x u => (mem_filter.mp u).2)) (sum_le_sum fun j hj => ?_)
  obtain ⟨l,e⟩ := mem_filter.mp hj
  have u := all_times t h a (hn.trans e)
  rw [density,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left u (normal_pos _).le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (normal_loss (Nat.le_of_lt_succ (mem_range.mp l)))
    (by positivity)

end
end Occupancy
end ConjectureLab.Collatz
