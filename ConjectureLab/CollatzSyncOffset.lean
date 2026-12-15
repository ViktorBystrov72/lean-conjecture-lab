module

public import ConjectureLab.CollatzSyncLocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A normalized displacement for the affine pair
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

def diff (j x y : ℕ) := (y:ℝ)/3^j - x

def offset (P : Node) := |diff P.gap P.x P.y|

theorem diff_shift (j a i x y : ℕ) :
    diff j (3^a*i+x) (3^(a+j)*i+y) = diff j x y := by
  unfold diff
  push_cast
  rw [pow_add]
  field_simp
  ring

theorem step_cast (x : ℕ) :
    2*(shortcut x:ℝ) = 3^tick x*x + (tick x:ℝ) := by
  exact_mod_cast double x

theorem diff_step (l : i+tick x = j+tick y) :
    2*diff i (shortcut x) (shortcut y) =
      3^tick x*diff j x y + ((tick y:ℝ)/3^i - tick x) := by
  have h : (3:ℝ)^i * 3^tick x = 3^j * 3^tick y := by rw [← pow_add,l,pow_add]
  have e : (3:ℝ)^tick y * y / 3^i = 3^tick x * ((y:ℝ)/3^j) := by
    field_simp
    linear_combination -(y:ℝ)*h
  unfold diff
  rw [mul_sub,← mul_div_assoc,step_cast,step_cast,add_div,e]
  ring

theorem tick_le (x : ℕ) : (tick x:ℝ) ≤ 1 := by
  exact_mod_cast (show tick x ≤ 1 by unfold tick; omega)

theorem abs_noise (i x y : ℕ) : |(tick y:ℝ)/3^i - tick x| ≤ 1 := by
  have g : 0 ≤ (tick y:ℝ)/3^i := by positivity
  have z : (tick y:ℝ)/3^i ≤ 1 := (div_le_iff₀ (by positivity)).mpr
    (by rw [one_mul]; exact (tick_le y).trans (one_le_pow₀ (by norm_num)))
  exact abs_le.mpr ⟨by linarith [tick_le x],by linarith [Nat.cast_nonneg (α := ℝ) (tick x)]⟩

theorem abs_step (l : i+tick x = j+tick y) :
    2*|diff i (shortcut x) (shortcut y)| ≤ 3^tick x*|diff j x y| + 1 := by
  rw [← abs_of_pos (by norm_num : (0:ℝ)<2),← abs_mul,diff_step l]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (by positivity : 0 < (3:ℝ)^tick x)]
  exact add_le_add le_rfl (abs_noise _ _ _)

end
end ConjectureLab.Collatz.Synchronization
