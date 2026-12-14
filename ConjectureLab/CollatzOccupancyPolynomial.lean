module

public import ConjectureLab.CollatzOccupancyCutoffs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Polynomial source windows at exponentially growing depths

At odd depth d = 2^j keep only starts x < d^b. The
complement loses a factor d^(-b(1-h)) with a summable
normalized remainder, including the logarithmic weight.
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

def savingOrder (b : ℕ) := (b:ℝ) * (1-exponent)
def observed (b j : ℕ) := partialRow (2^j) (b*j)
def omitted (b j : ℕ) := OddMass.row (2^j) - observed b j

theorem omitted_nonneg (b j : ℕ) : 0 ≤ omitted b j := sub_nonneg.mpr (partialRow_le _ _)

theorem observed_nonneg (b j : ℕ) : 0 ≤ observed b j := by
  unfold observed partialRow
  exact sum_nonneg fun _ _ => OddMass.term_nonneg _ _

theorem clock_ready (b : ℕ) : ∀ᶠ j in atTop, long (5*(b*j)) (2^j) := by
  have z (m : ℕ) := tendsto_pow_const_div_const_pow_of_one_lt m (by norm_num : (1:ℝ) < 2)
  have s := ((z 2).const_mul (25*(b:ℝ)^2)).add ((z 1).const_mul (15*(b:ℝ)))
  rw [mul_zero,mul_zero,add_zero] at s
  filter_upwards [s.eventually (gt_mem_nhds (show (0:ℝ) < 6 by norm_num))] with j h
  change 25*(b:ℝ)^2*((j:ℝ)^2 / 2^j) + 15*b*((j:ℝ)^1 / 2^j) < 6 at h
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_lt_iff₀ (by positivity)] at h
  have a : 5*((b:ℝ)*j)*(5*(b*j)+3) ≤ 6*2^j := by linarith only [h]
  unfold long
  exact_mod_cast a

theorem scale_poly (b j : ℕ) :
    scale (b*j) = weight (b*j) * ((↑((2:ℕ)^j):ℝ)^savingOrder b) := by
  rw [scale,damp,div_pow,div_div_eq_mul_div,mul_div_assoc]
  push_cast
  rw [Flux.power_two,savingOrder,mul_comm (b:ℝ),rpow_mul_natCast (by norm_num),
    rpow_sub (by norm_num),rpow_one,base_eq,← pow_mul,div_pow]

theorem errors_summable (p : 0 < b) :
    Summable (fun j => scale (b*j) * omitted b j) := by
  have a := allowance_sum.comp_injective (i := fun j => b*j)
    (fun _ _ h => Nat.eq_of_mul_eq_mul_left p h)
  refine a.of_norm_bounded_eventually_nat ?_
  filter_upwards [clock_ready b] with j l
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (scale_pos _).le (omitted_nonneg b j))]
  exact row_bound l

end
end Occupancy
end ConjectureLab.Collatz
