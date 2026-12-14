module

public import ConjectureLab.CollatzCutOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A ternary scale at each boundary vertex

The common offset H avoids negative exponents. It suffices that all
reference cells end at or below 3^H. Scaling the argument by three
in the right-endpoint coordinate adds exactly one to the scale.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Cuts
open Finset

noncomputable section

open Choices

variable {H x y z i j : ℕ}

theorem exists_scale (H z x : ℕ) : ∃ k : ℕ, 3^H * (x+1) ≤ 3^k * (z+1) := by
  have b : x+1 ≤ 3^x :=
    (Nat.lt_two_pow_self (n := x)).trans_le (Nat.pow_le_pow_left (by decide) x)
  refine ⟨H+x, ?_⟩
  rw [pow_add]
  exact (Nat.mul_le_mul_left _ b).trans (Nat.le_mul_of_pos_right _ (by omega))

def scale (H z x : ℕ) : ℕ := Nat.find (exists_scale H z x)

theorem scale_spec (H z x : ℕ) : 3^H * (x+1) ≤ 3^scale H z x * (z+1) :=
  Nat.find_spec (exists_scale H z x)

theorem scale_le : scale H z x ≤ j ↔ 3^H * (x+1) ≤ 3^j * (z+1) := by
  constructor
  · intro le
    exact (scale_spec H z x).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le))
  · exact Nat.find_min' (exists_scale H z x)

theorem scale_add_le (big : z+1 ≤ 3^H) :
    scale H z x + i ≤ j ↔ 3^(H+i) * (x+1) ≤ 3^j * (z+1) := by
  by_cases le : i ≤ j
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.add_comm (scale H z x), Nat.add_le_add_iff_left, scale_le, Nat.add_comm H,
      pow_add, pow_add, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_le_mul_left_iff (by positivity)]
  · have lt : 3^j * (z+1) < 3^(H+i) * (x+1) := by
      calc
        _ ≤ 3^j * 3^H := Nat.mul_le_mul_left _ big
        _ = 3^(j+H) := (pow_add _ _ _).symm
        _ < 3^(H+i) := Nat.pow_lt_pow_right (by decide) (by omega)
        _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
    omega

theorem scale_self (H z : ℕ) : scale H z z = H := by
  have h := scale_spec H z z
  have le := scale_le.mpr (le_refl (3^H * (z+1)))
  refine le_antisymm le (le_of_not_gt fun gt => ?_)
  exact not_lt_of_ge h (Nat.mul_lt_mul_of_pos_right
    (Nat.pow_lt_pow_right (by decide) gt) (by omega))

theorem scale_mono (H z : ℕ) (le : x ≤ y) : scale H z x ≤ scale H z y :=
  scale_le.mpr ((Nat.mul_le_mul_left _ (Nat.add_le_add_right le 1)).trans (scale_spec H z y))

theorem scale_exact (big : z+1 ≤ 3^H) (eq : x+1 = 3^i*(y+1)) :
    scale H z x = scale H z y + i := by
  have cmp (j : ℕ) : scale H z x ≤ j ↔ scale H z y + i ≤ j := by
    rw [scale_le, scale_add_le big, eq, pow_add, Nat.mul_assoc]
  exact le_antisymm ((cmp _).mpr le_rfl) ((cmp _).mp le_rfl)

/-- The reference cell contributes a strict increase just after every
one of its scaled right endpoints. -/
theorem scale_gap (big : z+1 ≤ 3^H) (eq : x+1 = 3^i*(z+1)) (lt : x < y) :
    scale H z x < scale H z y := by
  rw [scale_exact big eq, scale_self]
  by_contra! le
  have b := scale_le.mp le
  rw [pow_add, Nat.mul_assoc, ←eq] at b
  exact not_lt_of_ge b (Nat.mul_lt_mul_of_pos_left (by omega) (by positivity))

end
end Cuts
end ConjectureLab.Collatz
