module

public import ConjectureLab.CollatzSlopeLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A decaying fractional moment

All means use the entire ternary period as denominator and give
zero contribution to multiples of three. The moment of order
three halves already decays at a geometric rate.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace SlopeLaw
open Finset

noncomputable section

open InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

def avg (d : ℕ) (f : ℝ → ℝ) : ℝ := (∑ y ∈ units d, f (best y d))/3^d

def rootWeight (a : ℝ) : ℝ := a * Real.sqrt a

variable {f g : ℝ → ℝ}

theorem avg_le (d : ℕ) (h : ∀ a > 0, f a ≤ g a) : avg d f ≤ avg d g :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ _ => h _ (best_pos _ _)) (by positivity)

theorem avg_add (d : ℕ) (f g : ℝ → ℝ) :
    avg d (fun a => f a + g a) = avg d f + avg d g := by
  rw [avg,avg,avg,sum_add_distrib,add_div]

theorem avg_scale (d : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    avg d (fun a => c*f a) = c*avg d f := by
  rw [avg,avg,← mul_sum,mul_div_assoc]

theorem avg_const (d : ℕ) {c : ℝ} (h : 0 ≤ c) : avg d (fun _ => c) ≤ c := by
  have b : ((units d).card : ℝ) ≤ 3^d := by
    exact_mod_cast (card_filter_le (range (3^d)) (fun y => ¬3 ∣ y)).trans_eq (card_range _)
  rw [avg,sum_const,nsmul_eq_mul,div_le_iff₀ (by positivity),mul_comm c]
  exact mul_le_mul_of_nonneg_right b h

theorem fraction_single (d t : ℕ) :
    rootWeight (gain t d)/3^d ≤ (7/4:ℝ)^d * (99/280:ℝ)^t := by
  have p := gain_pos t d
  apply (sq_le_sq₀ (by unfold rootWeight; positivity) (by positivity)).mp
  rw [rootWeight,div_pow,mul_pow,Real.sq_sqrt p.le]
  have e : gain t d ^ 2 * gain t d / ((3:ℝ)^d)^2 = 3^d * (1/8:ℝ)^t := by
    rw [gain,show (1/8:ℝ) = (2^3)⁻¹ by norm_num,inv_pow,← pow_mul (2:ℝ),Nat.mul_comm 3,pow_mul]
    field_simp
  rw [e,mul_pow,← pow_mul (7/4:ℝ),Nat.mul_comm d,pow_mul,← pow_mul (99/280:ℝ),
    Nat.mul_comm t,pow_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by positivity)

theorem fraction_bound (pos : 0 < d) : avg d rootWeight ≤ (24/25:ℝ)^d := by
  calc
    _ ≤ (7/4:ℝ)^d * prices (99/280) d := by
      rw [avg,prices,mul_sum,div_eq_mul_inv,sum_mul]
      exact sum_le_sum fun y _ => by
        rw [← div_eq_mul_inv]
        exact fraction_single d (cost d y)
    _ ≤ (7/4:ℝ)^d * (99/280/(1-99/280))^d :=
      mul_le_mul_of_nonneg_left (prices_le (by norm_num) (by norm_num) pos) (by positivity)
    _ ≤ _ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

end
end SlopeLaw
end ConjectureLab.Collatz
