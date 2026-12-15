module

public import ConjectureLab.CollatzSyncRowBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A linear cost in the number of observed steps after averaging the comparison times
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

variable {D : ℕ} {f : ℕ → ℝ}

theorem rows_cond (h : OnBits b f) (p : ∀ x, 0 ≤ f x) (g : 100*n+H^2 ≤ t) :
    (H:ℝ)*restrict t f p (rows t b n) ≤
      100*n*(100*n*(132*pairConstant*avg t f)) := by
  have e : 0 ≤ 132*pairConstant*avg t f :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith [pair_pos])) ((avg t).nonneg p)
  have l (j : ℕ) (a : j ∈ range (100*n-b)) :
      (H:ℝ)*restrict t f p (row t (b+j)) ≤ 100*n*(132*pairConstant*avg t f) := by
    have := mem_range.mp a
    apply (row_cond h p (Nat.le_add_right b j) (by omega : b+j+H^2 ≤ t)).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : b+j+1 ≤ 100*n)) e
  apply (subadd (M := restrict t f p) (range (100*n-b)) (fun j => row t (b+j)) H _ l).trans
  apply mul_le_mul_of_nonneg_right
  · rw [card_range]
    exact_mod_cast Nat.sub_le (100*n) b
  exact mul_nonneg (by positivity) e

def rowConstant := 2653200*pairConstant

theorem row_pos : 1 ≤ rowConstant := by unfold rowConstant; linarith [pair_pos]

theorem loss_bound (a : 0 < n) (d : D+1 ≤ 2^n) (l : 2*b ≤ n)
    (h : OnBits b f) (p : ∀ x, 0 ≤ f x) (g : 100*n+H^2 ≤ t) :
    (H:ℝ)*restrict t f p (lost n D t) ≤ rowConstant*n*avg t f := by
  have e := (restrict t f p).mono (loss a d l (by omega : 100*n ≤ t))
  rw [Mass.scale,Mass.plus,Mass.scale,Mass.scale] at e
  have s := spine_cond h p g
  have r := rows_cond h p g
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ))
  unfold rowConstant
  linarith only [r,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) H),
    mul_le_mul_of_nonneg_left s (Nat.cast_nonneg (α := ℝ) n)]

end
end ConjectureLab.Collatz.Synchronization
