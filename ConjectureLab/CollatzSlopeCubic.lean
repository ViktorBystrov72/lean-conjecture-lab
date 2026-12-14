module

public import ConjectureLab.CollatzSlopeMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The third moment grows exponentially

Split the square at a moving threshold. Its part below the
threshold is bounded using the moment of order three halves.
The part above the threshold forces a large third moment.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace SlopeLaw
open Finset

noncomputable section

open InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

def cubic (d : ℕ) := avg d (fun a => a^3)

theorem split_square {c a : ℝ} (pc : 0 < c) (pa : 0 < a) :
    a^2 ≤ c * rootWeight a + (c^2)⁻¹*a^3 := by
  have h := Real.sq_sqrt pa.le
  rcases le_total (Real.sqrt a) c with l|l
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [rootWeight,← mul_assoc,mul_comm c a,mul_assoc,pow_two]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [← pow_two,h] using mul_le_mul_of_nonneg_right l (Real.sqrt_nonneg a)) pa.le
  apply le_add_of_nonneg_of_le (by unfold rootWeight; positivity)
  rw [inv_mul_eq_div,le_div_iff₀ (by positivity),pow_succ a 2]
  exact mul_le_mul_of_nonneg_left (((sq_le_sq₀ pc.le (Real.sqrt_nonneg a)).mpr l).trans_eq h)
    (by positivity)

theorem square_balance (d : ℕ) {c : ℝ} (pc : 0 < c) :
    c^2*(square d - c*avg d rootWeight) ≤ cubic d := by
  have h : square d ≤ c*avg d rootWeight + (c^2)⁻¹ * cubic d := by
    rw [cubic,← avg_scale,← avg_scale,← avg_add]
    exact avg_le (f := fun a => a^2) d fun _ p => split_square pc p
  rw [← le_div_iff₀' (by positivity : 0 < c^2),← inv_mul_eq_div]
  linarith only [h]

theorem cubic_bound (pos : 0 < d) :
    (7/16000:ℝ)^3 * ((25/24:ℝ)^2)^d ≤ cubic d := by
  let c := (7/16000:ℝ)*(25/24:ℝ)^d
  have p : 0 < c := by unfold c; positivity
  have h := mul_le_mul_of_nonneg_left (fraction_bound pos) p.le
  rw [show c*(24/25:ℝ)^d = 7/16000 by
    unfold c; rw [mul_assoc,← mul_pow]; norm_num] at h
  have l : 7/16000 ≤ square d - c * avg d rootWeight := by
    linarith only [square_ge pos,h]
  refine le_trans ?_ (square_balance d p)
  rw [show (7/16000:ℝ)^3 * ((25/24:ℝ)^2)^d = c^2*(7/16000) by
    unfold c
    rw [mul_pow,← pow_mul (25/24:ℝ),← pow_mul (25/24:ℝ),Nat.mul_comm 2]
    ring]
  exact mul_le_mul_of_nonneg_left l (by positivity)

theorem cubic_diverges : Tendsto cubic atTop atTop := by
  refine tendsto_atTop_mono' _ (eventually_atTop.2 ⟨1,fun _ h => cubic_bound h⟩) ?_
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < (25/24)^2)).const_mul_atTop
    (by norm_num)

end
end SlopeLaw
end ConjectureLab.Collatz
