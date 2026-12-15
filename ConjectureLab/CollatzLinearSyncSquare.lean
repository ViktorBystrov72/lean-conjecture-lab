module

public import ConjectureLab.CollatzLinearSyncDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The square of the positive part under a biased digit choice
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearSync

open Finset Partners Real Synchronization Tilt
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W D J M : ℕ}

def square (x : ℝ) := max x 0 ^ 2

theorem square_pos (x : ℝ) : 0 ≤ square x := sq_nonneg _

theorem square_mono : Monotone square := by
  intro a b l
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max l le_rfl) _

theorem square_change (x y : ℝ) :
    square (x+y) ≤ square x+2*max x 0*y+y^2 := by
  rcases le_total (x+y) 0 with h|h
  · rw [square,max_eq_right h,square]
    linarith only [sq_nonneg (max x 0+y)]
  rw [square,max_eq_left h,square]
  have l := pow_le_pow_left₀ h (add_le_add_left (le_max_left x 0) y) 2
  linarith only [l]

theorem mix_square (R : Row) (x y z m : ℝ) (a : mix bias R y z ≤ 0)
    (b : y^2 ≤ m) (c : z^2 ≤ m) :
    mix bias R (square (x+y)) (square (x+z)) ≤ square x + m := by
  have h := mix_mono bias R (square_change x y) (square_change x z)
  rw [mix_plus,mix_plus,mix_same,mix_scale] at h
  have k := (mix_mono bias R b c).trans_eq (mix_same bias R m)
  have l := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (le_max_right x 0)) a
  linarith only [h,k,l]

theorem mix_sum (R : Row) (S : Finset Row) (f g : Row → ℝ) :
    mix bias R (∑ P ∈ S, f P) (∑ P ∈ S, g P) =
      ∑ P ∈ S, mix bias R (f P) (g P) := by
  simp only [mix,mul_sum,sum_add_distrib]

theorem pick_digit (R : Row) (f : ℕ → ℝ) :
    ∃ i ≤ 1, f i ≤ mix bias R (f 0) (f 1) := by
  rcases le_total (f 0) (f 1) with h|h
  · exact ⟨0,by decide,(mix_same bias R _).symm.trans_le (mix_mono _ _ le_rfl h)⟩
  exact ⟨1,le_rfl,(mix_same bias R _).symm.trans_le (mix_mono _ _ h le_rfl)⟩

end
end ConjectureLab.Collatz.LinearSync
