module

public import ConjectureLab.CollatzLinearSyncLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A conditional first moment for the number of distinct labels
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearSync

open Finset Partners Real Synchronization Tilt
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W D J M : ℕ}

theorem rare_cost (l : b ≤ n) (h : 100*(2*n) ≤ t) (v : D+1 ≤ 2^n) (r : ℕ) :
    (2:ℝ)^n*restrict t (pick b r) (pick_nonneg b r) (rare (2*n) D) ≤ 1 := by
  have e : 2^b*(D+1) ≤ 2^(2*n) := by
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) l) v
  have g := part_bound (pick_le b r) h e
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : n ≤ 2*n))
    ((avg t).nonneg (part_nonneg (pick_nonneg b r) (2*n) D))).trans g

theorem coefficient : 201+130*200*200*132*pairConstant ≤ (2:ℝ)^200 := by
  norm_num [pairConstant,Synchronization.reserve]

theorem count_mean (a : 0 < n) (l : b ≤ n) (u : r < 2^b) (v : D+1 ≤ 2^n)
    (h : 100*(2*n)+H^2 ≤ t) (m : H ≤ n) :
    (H:ℝ)*avg (t-b) (fun z => count t D (2^b*z+r)) ≤ 2^200*n := by
  let A := restrict t (pick b r) (pick_nonneg b r)
  have w : b ≤ t := by omega
  have e : 100*(2*n) ≤ t := by omega
  have f := A.mono (label_count a l e v)
  have c : A (fun _ => (200:ℝ)*n) = 200*n := by
    change avg t (fun x => pick b r x * (200*n)) = _
    rw [pick_avg u w,avg_const]
  rw [Mass.scale,Mass.plus,Mass.plus,c,Mass.scale,Mass.scale] at f
  have q : (H:ℝ)*A (rows t b (2*n)) ≤ 200*n*(200*n*(132*pairConstant)) := by
    have g := rows_cond (pick_bits b r) (pick_nonneg b r) h
    rw [pick_one u w] at g
    push_cast at g
    exact g.trans_eq (by ring)
  have p : (2:ℝ)^n*A (rare (2*n) D) ≤ 1 := rare_cost l e v r
  have j : (H:ℝ) ≤ n := by exact_mod_cast m
  have y : (n:ℝ)*A (count t D) ≤ 201*n+130*A (rows t b (2*n)) := by
    linarith only [f,mul_le_mul_of_nonneg_left p (Nat.cast_nonneg (α := ℝ) n)]
  have z : A (count t D) = avg (t-b) (fun z => count t D (2^b*z+r)) :=
    pick_avg u w _
  rw [← z]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ))
  linarith only [mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α := ℝ) H),q,
    mul_le_mul_of_nonneg_right j (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_right coefficient (sq_nonneg (n:ℝ))]

end
end ConjectureLab.Collatz.LinearSync
