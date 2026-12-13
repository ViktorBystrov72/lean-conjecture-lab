module

public import ConjectureLab.CollatzMixedCodes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Uniform decay of a mixed fractional moment

A sum over the full Cartesian product of binary and ternary
residues bounds the contribution of the chosen codes. The normalized
sum of the suffix weights is bounded uniformly in the suffix depth.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace MixedSlopes
open Finset

noncomputable section

open SlopeLaw InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

def fraction (i d : ℕ) : ℝ :=
  (∑ y ∈ units (d+i), Real.sqrt (best y i) * rootWeight (best y (d+i))) / 3^(d+i)

theorem sum_codes (pi : 0 < i) (pd : 0 < d) :
    (∑ y ∈ units (d+i), Real.sqrt (best y i) * rootWeight (best y (d+i))) ≤
      ∑ c ∈ codes i d, weight i d c := by
  classical
  choose! f hf fit using fun y (a : y ∈ units (d+i)) => fits_exists pi pd a
  apply sum_le_sum_of_injOn f
  · intro x hx y hy e
    exact (fit x hx).unique (by rw [e]; exact fit y hy)
  · exact image_subset_iff.mpr hf
  · exact fun y a => (Fits.product (fit y a) pi pd).le
  · exact fun _ _ _ => weight_nonneg _ _ _

theorem weight_sum (i d : ℕ) :
    (∑ c ∈ codes i d, weight i d c) =
      (∑ t ∈ range (Frontier.worst (d+i)+1), gain t i ^ 2 * fees i t) *
        ∑ z ∈ units d, rootWeight (best z d) := by
  rw [codes,sum_sigma,sum_mul]
  apply sum_congr rfl
  intro t _
  rw [sum_product,fees, mul_sum (a := gain t i ^ 2),sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  rfl

theorem fraction_le (pi : 0 < i) (pd : 0 < d) :
    fraction i d ≤ 22*(24/25:ℝ)^d := by
  have h := sum_codes pi pd
  rw [weight_sum] at h
  have a := SlopeLaw.fraction_bound pd
  rw [avg,div_le_iff₀ (by positivity)] at a
  rw [fraction,div_le_iff₀ (by positivity)]
  apply h.trans
  refine le_trans (mul_le_mul (fees_normalized pi _) a ?_ (by positivity)) ?_
  · exact sum_nonneg fun _ _ => mul_nonneg (best_pos _ _).le (Real.sqrt_nonneg _)
  · rw [pow_add]
    exact le_of_eq (by ring)

end
end MixedSlopes
end ConjectureLab.Collatz
