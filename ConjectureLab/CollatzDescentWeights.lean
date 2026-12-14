module

public import ConjectureLab.CollatzDescentDyadic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Power weights within a dyadic interval

Since the endpoints differ by a factor of two, passing
between an individual power weight and a weight per block
costs at most a factor of 2^|a|. All exponents are real.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}

open Real

def weight (a : ℝ) (f : ℕ → ℝ) (x : ℕ) := if x = 0 then 0 else (x:ℝ)^(-a) * f x

variable {f g : ℕ → ℝ}

@[simp] theorem weight_zero (a : ℝ) (f : ℕ → ℝ) : weight a f 0 = 0 := by simp [weight]

theorem weight_pos (a : ℝ) (h : ∀ x, 0 ≤ f x) (x : ℕ) : 0 ≤ weight a f x := by
  unfold weight
  split
  · exact le_rfl
  exact mul_nonneg (by positivity) (h x)

theorem power_change (p : 0 < u) (b : u ≤ 2*v) (c : v ≤ 2*u) (q : ℝ) :
    u^q ≤ 2^|q| * v^q := by
  have l : 0 < v := by linarith
  rcases le_total 0 q with a|a
  · rw [abs_of_nonneg a,← mul_rpow (by norm_num) l.le]
    exact rpow_le_rpow p.le b a
  have e := rpow_le_rpow l.le c (neg_nonneg.mpr a)
  rw [mul_rpow (by norm_num) p.le,rpow_neg l.le,rpow_neg p.le] at e
  rw [abs_of_nonpos a]
  have := rpow_pos_of_pos p q
  have := rpow_pos_of_pos l q
  field_simp at e
  linarith only [e]

theorem power_block (a : ℝ) (k : ℕ) : ((2:ℝ)^k)^(-a) = 1 / (2^a)^k := by
  rw [Flux.power_two,rpow_neg (by norm_num),inv_pow,one_div]

theorem block_comp (a : ℝ) (h : ∀ x, 0 ≤ f x) (k : ℕ) :
    block (weight a f) k ≤ 2^|a| * (block f k / (2^a)^k) ∧
    block f k / (2^a)^k ≤ 2^|a| * block (weight a f) k := by
  have eq : block f k / (2^a)^k = ((2:ℝ)^k)^(-a) * block f k := by
    rw [power_block,one_div,inv_mul_eq_div]
  rw [eq,block,block,mul_sum,mul_sum,mul_sum]
  have both (i : ℕ) (b : i ∈ range (2^k)) :
      (0:ℝ) < ((2^k+i:ℕ):ℝ) ∧ ((2^k+i:ℕ):ℝ) ≤ 2*2^k ∧
      (2:ℝ)^k ≤ 2*((2^k+i:ℕ):ℝ) := by
    rw [mem_range] at b
    exact ⟨by positivity,by exact_mod_cast (show 2^k+i ≤ 2*2^k by omega),
      by exact_mod_cast (show 2^k ≤ 2*(2^k+i) by omega)⟩
  constructor
  · refine sum_le_sum fun i b => ?_
    obtain ⟨p,u,v⟩ := both i b
    rw [weight,ite_eq_right (by positivity),← mul_assoc]
    simpa only [abs_neg] using mul_le_mul_of_nonneg_right (power_change p u v (-a)) (h (2^k+i))
  refine sum_le_sum fun i b => ?_
  obtain ⟨p,u,v⟩ := both i b
  rw [weight,ite_eq_right (by positivity),← mul_assoc]
  simpa only [abs_neg] using mul_le_mul_of_nonneg_right
    (power_change (by positivity) v u (-a)) (h (2^k+i))

end
end Descent
end ConjectureLab.Collatz
