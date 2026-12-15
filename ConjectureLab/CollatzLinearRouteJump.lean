module

public import ConjectureLab.CollatzLinearRouteCircle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A premature nonzero carry has small squared weight
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearRoute

open Finset Route Real
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t l d r : ℕ} {a : Bool} {w v u : List Bool}
variable {e f : List ℤ} {z : ℝ}
theorem scaled_small (a : Bool) (p : 2^(h+256)*|z| ≤ (1:ℝ)) :
    |2^span a*z/81| ≤ 1/2^56 ∧ 2^h*(2^56*|2^span a*z/81|) ≤ 1 := by
  have e := mul_le_mul_of_nonneg_left (abs_nonneg z) (by positivity : (0:ℝ) ≤ 2^h)
  have f : |z| ≤ 2^h*|z| := le_mul_of_one_le_left (abs_nonneg z)
    (one_le_pow₀ (by norm_num))
  rw [abs_div,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^span a),abs_of_pos
    (by norm_num : 0 < (81:ℝ))]
  rw [pow_add,mul_right_comm] at p
  have g := abs_nonneg z
  cases a <;> norm_num [span] <;> constructor <;> linarith only [p,f,g,e]

theorem jump_bound (l : 0 < n) (q : carry n x a ≠ 0)
    (p : 2^(h+256)*|location (n-1) (parent n x a)| ≤ (1:ℝ)) :
    2^h*amplitude n x ≤ 1 := by
  let y := location (n-1) (parent n x a)
  let u := 2^span a*y/81
  obtain ⟨b,c⟩ := scaled_small a p
  change |u| ≤ 1/2^56 at b
  change 2^h*(2^56*|u|) ≤ 1 at c
  let v := point n x / turn u
  have e : v^3 = turn (location n x-3*u) := by
    unfold v
    rw [div_pow,point_cube,turn_pow,turn_quotient]
    norm_num
  have t : 27*(location n x-3*u) = ((-carry n x a:ℤ):ℝ) := by
    dsimp [u,y]
    rw [location_step l,Int.cast_neg]
    ring
  have g : location n x-3*u ≠ 0 := by
    intro f
    rw [f,mul_zero] at t
    exact neg_ne_zero.mpr q (by exact_mod_cast t.symm)
  obtain ⟨o,w⟩ := location_range n x
  have f := abs_le.mp b
  have d := near_zero _ e (by linarith) (by linarith) g t
  have a₁ : ‖v‖ = 1 := by unfold v; rw [norm_div,point_norm,turn_norm,div_one]
  have a₂ : v*turn u = point n x :=
    div_mul_cancel₀ _ (norm_ne_zero_iff.mp (by rw [turn_norm]; norm_num))
  have s := perturb a₁ d u
  rw [a₂] at s
  exact (mul_le_mul_of_nonneg_left s (by positivity)).trans c

theorem jump_weight (l : 0 < n) (q : carry n x a ≠ 0)
    (p : 2^(h+256)*|location (n-1) (parent n x a)| ≤ (1:ℝ)) :
    fourier.value n x ≤ (1/4:ℝ)^h := by
  have u := amp_low n x
  have b := pow_le_pow_left₀ (by positivity) (jump_bound l q p) 2
  rw [mul_pow,one_pow,← pow_mul,mul_comm h,pow_mul] at b
  rw [one_div,inv_pow,← one_div,le_div_iff₀ (by positivity),mul_comm]
  rw [show (2:ℝ)^2=4 by norm_num] at b
  exact b

end
end ConjectureLab.Collatz.LinearRoute
