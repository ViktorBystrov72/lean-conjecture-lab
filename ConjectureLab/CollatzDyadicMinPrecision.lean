module

public import ConjectureLab.CollatzDyadicMinLeft
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite binary precision that captures every normalized minimum
-/

@[expose] public section
namespace ConjectureLab.Collatz.DyadicMin

open Finset Filter Partners Frontier Savings Spectrum
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


theorem time_divides (pn : 0 < n) (d : ℕ) : 2^d ∣ orbit grow d n := by
  obtain ⟨t,rfl⟩ := odd_clock pn d
  rw [restore]
  exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ (oddSteps_le _ _)) _

theorem enough (pn : 0 < n) (d : ℕ) : 2^(4*d) ∣ orbit grow d (2^(3*d)*n) := by
  rw [grow_scale,show 4*d=3*d+d by omega,pow_add]
  exact Nat.mul_dvd_mul (dvd_refl _) (time_divides pn _)

/-- The numerator at denominator 2^(3d). -/
def low (d n : ℕ) := left d (2^(3*d)*n)

theorem low_image (d n : ℕ) : orbit grow d (low d n) = 2^(3*d)*orbit grow d n := by
  rw [low,left_image,grow_scale]

theorem low_pos (pn : 0 < n) (d : ℕ) : 0 < low d n :=
  left_pos (by positivity) d

theorem low_le (pn : 0 < n) (e : orbit grow d y = 2^k*orbit grow d n) :
    2^k*low d n ≤ 2^(3*d)*y := by
  have u : orbit grow d (2^(3*d)*y) = orbit grow d (2^k*(2^(3*d)*n)) := by
    rw [grow_scale,grow_scale,grow_scale,e,mul_left_comm]
  have a := left_le u
  rw [raise (enough pn d)] at a
  exact a

theorem exact_precision (pn : 0 < n) (d k : ℕ) :
    left d (2^(k+3*d)*n) = 2^k*low d n := by
  rw [pow_add,mul_assoc,raise (enough pn d)]
  rfl

theorem monotone (pn : 0 < n) (i : ℕ) :
    low (i+1) n ≤ 2^3*low i n := by
  have e : orbit grow (i+1) (low i n) = 2^(3*i)*orbit grow (i+1) n := by
    rw [grow_add,low_image,grow_scale,grow_add i]
  have a := low_le pn e
  rw [mul_add,pow_add,mul_assoc] at a
  exact Nat.le_of_mul_le_mul_left a (by positivity)

end
end ConjectureLab.Collatz.DyadicMin
