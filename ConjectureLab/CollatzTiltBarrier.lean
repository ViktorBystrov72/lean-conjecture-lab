module

public import ConjectureLab.CollatzTiltRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Controlling trajectories that overtake the reference
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

variable (θ : Bias)

def loss (x : ℝ) := max (1-x^3) 0
def excess (P : Duo) := loss (ratio θ P)

theorem loss_zero {x : ℝ} (h : 1 ≤ x) : loss x = 0 :=
  max_eq_right (sub_nonpos.mpr (one_le_pow₀ h))

theorem loss_cube {x : ℝ} (p : 0 ≤ x) (h : x ≤ 1) : loss x = 1-x^3 :=
  max_eq_left (sub_nonneg.mpr (pow_le_one₀ p h))

theorem loss_anti {x y : ℝ} (p : 0 ≤ x) (h : x ≤ y) : loss y ≤ loss x :=
  max_le_max (sub_le_sub_left (pow_le_pow_left₀ p h _) _) le_rfl

theorem cube_gain :
    1 ≤ (1+θ.η)/2/(radix θ)^3 + (1-θ.η)/2*(radix θ)^3 := by
  have p := θ.pos
  have b : 1+θ.η ≤ (1-θ.η)*(radix θ)^3 := by
    have e := mul_le_mul_of_nonneg_left
      (one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ θ.η) 3) (by linarith [θ.small] : 0 ≤ 1-θ.η)
    unfold radix
    push_cast at e
    nlinarith only [e,p,θ.small]
  have a := mul_nonneg
    (sub_nonneg.mpr (one_le_pow₀ (n := 3) (radix_gt θ).le)) (sub_nonneg.mpr b)
  apply le_of_mul_le_mul_right _ (pow_pos (radix_pos θ) 3)
  rw [add_mul,div_mul_cancel₀ _ (pow_pos (radix_pos θ) _).ne']
  linarith only [a]

theorem loss_step {x : ℝ} (p : 0 < x) (u : x * radix θ ≤ 1) :
    (1+θ.η)/2*loss (x/radix θ) + (1-θ.η)/2*loss (x*radix θ) ≤ loss x := by
  have r := radix_pos θ
  have h := (le_mul_of_one_le_right p.le (radix_gt θ).le).trans u
  have e := (div_le_self p.le (radix_gt θ).le).trans h
  rw [loss_cube (by positivity) e,loss_cube (by positivity) u,loss_cube p.le h,
    div_pow,mul_pow x]
  have v := mul_le_mul_of_nonneg_right (cube_gain θ) (pow_nonneg p.le 3)
  rw [add_mul,div_mul_eq_mul_div,mul_div_assoc] at v
  linarith only [v]

theorem boundary_cost :
    loss (1/radix θ) ≤ 3*θ.η := by
  have q := radix_pos θ
  have p : 1-θ.η ≤ 1/radix θ := by
    rw [le_div_iff₀ q,radix]
    nlinarith [sq_nonneg θ.η]
  have h : 0 ≤ 1-θ.η := by linarith [θ.small]
  refine (loss_anti h p).trans ?_
  rw [loss_cube h (by linarith [θ.pos])]
  linarith only [mul_nonneg (sq_nonneg θ.η) (by linarith [θ.small] : 0 ≤ 3-θ.η)]

end
end ConjectureLab.Collatz.Tilt
