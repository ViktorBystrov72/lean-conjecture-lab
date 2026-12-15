module

public import ConjectureLab.CollatzSyncOffset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform contraction of the fractional moment over the two children
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

def offspring (a g x y : ℕ) := sorted (label 1 a x) (label 1 (a+g) y)

theorem offset_step (a g x y : ℕ) :
    2*offset (offspring a g x y) ≤ (3:ℝ)^tick x*|diff g x y| + 1 := by
  rw [offspring,one_label,one_label,sorted]
  simp only
  split
  · rename_i h
    exact abs_step (by simp only; omega)
  rename_i h
  have u : tick x ≤ 1 := by unfold tick; omega
  have v : tick y ≤ 1 := by unfold tick; omega
  have r : g=0 := by omega
  have b := abs_step (x := y) (y := x) (i := a+tick x-(a+g+tick y)) (j := g) (by omega)
  have e : |diff g y x| = |diff g x y| := by simp [diff,r,abs_sub_comm]
  rw [e] at b
  exact b.trans (add_le_add (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (by omega : tick y ≤ tick x)) (abs_nonneg _)) le_rfl)

theorem child_offset (P : Node) (i : ℕ) :
    2*offset (P.child i) ≤ (3:ℝ)^tick (3^P.a*i+P.x)*offset P+1 := by
  have b := offset_step P.a P.gap (3^P.a*i+P.x) (3^(P.a+P.gap)*i+P.y)
  rw [diff_shift] at b
  exact b

def amplitude (P : Node) := √(offset P)

def factor (b : ℕ) : ℝ := if b=0 then 71/100 else 123/100

theorem factor_sq (x : ℕ) : (3:ℝ)^tick x ≤ 2*factor (tick x)^2 := by
  rcases (show tick x = 0 ∨ tick x = 1 by unfold tick; omega) with e|e <;>
    rw [e] <;> norm_num [factor]

theorem factor_pos (j : ℕ) : 0 ≤ factor j := by unfold factor; split <;> norm_num

theorem amp_step (P : Node) (i : ℕ) :
    amplitude (P.child i) ≤ factor (tick (3^P.a*i+P.x))*amplitude P + live P := by
  by_cases h : P.left=P.right
  · have e : (P.child i).gap = 0 ∧ (P.child i).x = (P.child i).y := by
      simp [Node.child,h,sorted]
    have g : amplitude (P.child i) = 0 := by simp [amplitude,offset,diff,e.1,e.2]
    rw [g]
    exact add_nonneg (mul_nonneg (factor_pos _) (sqrt_nonneg _)) (live_nonneg _)
  rw [show live P = 1 from yes h]
  have hp := mul_nonneg (factor_pos (tick (3^P.a*i+P.x))) (sqrt_nonneg (offset P))
  have w := mul_le_mul_of_nonneg_right (factor_sq (3^P.a*i+P.x))
    (show 0 ≤ offset P from abs_nonneg _)
  unfold amplitude
  apply (sqrt_le_iff).mpr
  refine ⟨by linarith only [hp],?_⟩
  rw [add_sq,mul_pow,sq_sqrt (show 0 ≤ offset P from abs_nonneg _)]
  linarith only [w,hp,child_offset P i]

end
end ConjectureLab.Collatz.Synchronization
