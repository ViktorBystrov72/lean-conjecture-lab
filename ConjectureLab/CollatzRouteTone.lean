module

public import ConjectureLab.CollatzRouteSelection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Fourier factor of one complete block of 27 exponents
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Real

open Mixing
open scoped ComplexConjugate

def point (n x : ℕ) := (root (27^n*3))^x

def tone (z : ℂ) := ‖𝔼 i ∈ range 27, z^(4^i)‖

def amplitude (n x : ℕ) := tone (point n x)

theorem point_norm (n x : ℕ) : ‖point n x‖ = 1 := by
  have q : Primitive (27^n) (root (27^n*3)) := root_test (by positivity)
  rw [point,norm_pow,q.norm (by positivity),one_pow]

theorem tone_pos (z : ℂ) : 0 ≤ tone z := norm_nonneg _

theorem tone_le {z : ℂ} (h : ‖z‖ = 1) : tone z ≤ 1 := by
  apply (norm_mean _ _).trans
  apply expect_le (nonempty_range_iff.mpr (by decide))
  intro i _
  rw [norm_pow,h,one_pow]

theorem amp_low (n x : ℕ) : 0 ≤ amplitude n x := tone_pos _

theorem amp_high (n x : ℕ) : amplitude n x ≤ 1 := tone_le (point_norm _ _)

theorem tone_pair {z : ℂ} (h : ‖z‖ = 1) : tone z ≤ (‖1+z^3‖+25)/27 := by
  rw [tone,expect_eq_sum_div_card,norm_div,Complex.norm_natCast,card_range,Nat.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have l : ‖∑ i ∈ range 25, z^(4^(2+i))‖ ≤ 25 := by
    apply (norm_sum_le _ _).trans
    simp only [norm_pow,h,one_pow,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat,mul_one,le_refl]
  rw [show (27:ℕ)=2+25 by rfl,sum_range_add]
  apply (norm_add_le _ _).trans
  apply add_le_add _ l
  rw [sum_range_succ,sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,pow_one,
    show z^(4:ℕ) = z*z^3 by ring,← mul_one_add,norm_mul,h,one_mul]

theorem strict_pair {z : ℂ} (h : ‖z‖ = 1) (ne : z ≠ 1) : ‖1+z‖ < 2 := by
  have a := Complex.normSq_pos.mpr (sub_ne_zero.mpr ne.symm)
  rw [Complex.normSq_sub,Complex.normSq_one,Complex.normSq_eq_norm_sq z,h] at a
  have b : ‖1+z‖^2 < (2:ℝ)^2 := by
    rw [Complex.sq_norm,Complex.normSq_add,Complex.normSq_one,Complex.normSq_eq_norm_sq z,h]
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) b

end
end ConjectureLab.Collatz.Route
