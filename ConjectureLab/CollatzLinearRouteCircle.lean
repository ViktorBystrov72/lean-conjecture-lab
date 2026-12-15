module

public import ConjectureLab.CollatzRouteScale
public import ConjectureLab.LogTwoThreeCertificate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A bound near a zero of a Fourier factor
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearRoute

open Finset Route Real
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t l d r : ℕ} {a : Bool} {w v u : List Bool}
variable {e f : List ℤ} {z : ℝ}
open Mixing

theorem turn_pow (x : ℝ) (j : ℕ) : (turn x)^j = turn (j*x) := by
  rw [turn,turn,← Complex.exp_nat_mul]
  push_cast
  simp only [mul_assoc]

theorem turn_int (k : ℤ) : turn (k:ℝ) = 1 := by
  rw [turn,Complex.exp_eq_one_iff]
  exact ⟨k,by push_cast; rfl⟩

theorem turn_quotient (x y : ℝ) : turn x / turn y = turn (x-y) := by
  rw [turn,turn,turn,← Complex.exp_sub]
  push_cast
  rw [sub_mul]

theorem turn_diff (x : ℝ) : ‖turn x-1‖ ≤ 8*|x| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x*(2*π))
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*π)] at h
  rw [show turn x = Complex.exp (Complex.I*(↑(x*(2*π)):ℂ)) by
    unfold turn; push_cast; ring_nf]
  apply h.trans
  linarith only [mul_le_mul_of_nonneg_left pi_le_four (abs_nonneg x)]

theorem near_zero {v : ℂ} (u : ℝ)
    (e : v^3 = turn u) (p : -1 < u) (q : u < 1)
    (nz : u ≠ 0) {k : ℤ} (t : 27*u = (k:ℝ)) :
    (𝔼 j ∈ range 27, v^(4^j)) = 0 := by
  apply complete (r := 3)
  · rw [show (3:ℕ)^(3+1) = 3*27 by rfl,pow_mul,e,turn_pow]
    norm_num only [Nat.cast_ofNat,t,turn_int]
  rw [e]
  exact turn_ne p q nz

theorem perturb {v : ℂ} (h : ‖v‖ = 1)
    (e : (𝔼 j ∈ range 27, v^(4^j)) = 0) (u : ℝ) :
    tone (v*turn u) ≤ 2^56*|u| := by
  rw [tone,← sub_zero (𝔼 j ∈ range 27, (v*turn u)^(4^j)),← e,← expect_sub_distrib]
  apply (norm_mean _ _).trans
  apply expect_le (nonempty_range_iff.mpr (by decide))
  intro i hi
  rw [mul_pow,← mul_sub_one,norm_mul,norm_pow,h,one_pow,one_mul,turn_pow]
  apply (turn_diff _).trans
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),← mul_assoc]
  have a : (↑(4^i:ℕ):ℝ) ≤ 4^26 := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 4) (by have := mem_range.mp hi; omega : i ≤ 26)
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

end
end ConjectureLab.Collatz.LinearRoute
