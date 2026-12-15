module

public import ConjectureLab.CollatzTiltBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Only equal counts can increase the expected excess past the reference
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

variable (θ : Bias)

theorem above_ratio {P : Duo} (h : P.row.1 < P.ref.1) : radix θ ≤ ratio θ P := by
  rw [ratio,le_div_iff₀ (pow_pos (radix_pos θ) _),← pow_succ']
  exact pow_le_pow_right₀ (radix_gt θ).le h

theorem below_ratio {P : Duo} (h : P.ref.1 < P.row.1) : ratio θ P * radix θ ≤ 1 := by
  rw [ratio,div_mul_eq_mul_div,← pow_succ,div_le_one (pow_pos (radix_pos θ) _)]
  exact pow_le_pow_right₀ (radix_gt θ).le h

theorem crossing_cost (P : Duo) :
    advance θ (excess θ) P ≤ excess θ P + (3*θ.η)*returns P := by
  have p := ratio_pos θ P
  have b := radix_gt θ
  have q := mul_nonneg (by linarith [θ.pos] : 0 ≤ 3*θ.η) (returns_nonneg P)
  by_cases h : P.see.mixed
  · unfold excess
    rw [ratio_move θ h loss]
    rcases lt_trichotomy P.row.1 P.ref.1 with l|l|l
    · have e := (one_le_div (radix_pos θ)).mpr (above_ratio θ l)
      have f := one_le_mul_of_one_le_of_one_le (ratio_ge θ l.le) b.le
      rw [loss_zero e,loss_zero f,loss_zero (ratio_ge θ l.le)]
      linarith only [q]
    · have a : P.see.gap=0 := by rw [gap_value,l]; omega
      rw [mixed_return h a,ratio_one θ a,one_mul,loss_zero b.le,loss_zero le_rfl]
      have e := mul_le_mul_of_nonneg_left (boundary_cost θ)
        (by linarith [θ.pos] : 0 ≤ (1+θ.η)/2)
      nlinarith only [e,θ.pos,θ.small]
    exact (loss_step θ p (below_ratio θ l)).trans (le_add_of_nonneg_right q)
  simp only [advance,excess,ratio_hold θ h 0 (by decide),ratio_hold θ h 1 le_rfl,mix_same]
  exact le_add_of_nonneg_right q

theorem excess_bound (P : Duo) (l : P.row.1 ≤ P.ref.1) (h : flux P ≤ 1) (t : ℕ) :
    mean θ t P (excess θ) ≤ 3*θ.η*2^460 := by
  have a := (visitSum θ t P).mono (crossing_cost θ)
  rw [Mass.plus,Mass.scale] at a
  have b : excess θ P = 0 := loss_zero (ratio_ge θ l)
  have e := telescope θ P (excess θ) t
  rw [b] at e
  exact le_trans (by linarith only [a,e]) (mul_le_mul_of_nonneg_left (uniform_returns θ P h t)
    (by linarith [θ.pos] : 0 ≤ 3*θ.η))

end
end ConjectureLab.Collatz.Tilt
