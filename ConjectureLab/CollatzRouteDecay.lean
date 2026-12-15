module

public import ConjectureLab.CollatzRouteMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A fixed exponential gain per recorded carry position
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

def gain : ℝ := 16/15

def small (z : ℝ) : Prop := 0 ≤ z ∧ 2^166*z ≤ 1/6

theorem gain_gt : 1 < gain := by norm_num [gain]

theorem gain_pos : 0 < gain := lt_trans zero_lt_one gain_gt

variable {z : ℝ}

theorem large_decay (hz : small z) (p : 256 ≤ t) :
    gain^t * (164*(256*(3/4:ℝ)^t)*(1+2^166*z)^t) ≤ 1 := by
  have a : gain * (3/4)*(1+2^166*z) ≤ 14/15 := by
    unfold gain
    linarith only [hz.2]
  have b : 0 ≤ gain*(3/4)*(1+2^166*z) := by
    have := hz.1
    have := gain_pos
    positivity
  calc
    _ = (164*256)*(gain*(3/4)*(1+2^166*z))^t := by simp only [mul_pow]; ring
    _ ≤ (164*256)*(14/15:ℝ)^t :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b a _) (by norm_num)
    _ ≤ (164*256)*(14/15:ℝ)^256 := by
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) p) (by norm_num)
    _ ≤ 1 := by norm_num

theorem first_decay (g : x ∈ active b n) (hz : small z)
    (q : k ≤ n) (d : fits (height n x) k) :
    gain^readout (height n x) * (𝔼 w ∈ flips k, z^hits n x (first n x w)) ≤ 1 := by
  have h := gain_pos
  by_cases p : 256 ≤ readout (height n x)
  · exact (mul_le_mul_of_nonneg_left (initial_moment g hz.1 q d)
      (by positivity)).trans (large_decay hz p)
  have l : z ≤ 1 := by linarith only [hz.2]
  have s : (𝔼 w ∈ flips k, z^hits n x (first n x w)) ≤ z := by
    apply expect_le (has_flips _)
    intro w hw
    have a := d w hw
    have m := first_marked (w := w) g (by rw [mem_flips.mp hw]; exact a)
    simpa only [pow_one] using pow_le_pow_of_le_one hz.1 l m
  calc
    _ ≤ gain^readout (height n x)*z := mul_le_mul_of_nonneg_left s (by positivity)
    _ ≤ 2^166*z := by
      apply mul_le_mul_of_nonneg_right _ hz.1
      apply (pow_le_pow_right₀ gain_gt.le (le_of_not_ge p)).trans
      norm_num [gain]
    _ ≤ 1 := hz.2.trans (by norm_num)

end
end ConjectureLab.Collatz.Route
