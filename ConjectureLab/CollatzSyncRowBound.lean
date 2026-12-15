module

public import ConjectureLab.CollatzSyncExponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A bound for each row valid under conditioning on any earlier prefix
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

variable {f : ℕ → ℝ} {M : Mass ℕ}

theorem cell_shift (s k z r : ℕ) :
    cell s k (2^s*z+r) = 3^k*z+cell s k r := by
  rw [cell,mul_add,mul_left_comm,Nat.mul_add_div (Nat.two_pow_pos s)]
  rfl

theorem links_cond (h : OnBits b f) (p : ∀ x, 0 ≤ f x) (l : b ≤ s)
    (g : s+H^2 ≤ t) (k : ℕ) :
    (H:ℝ)*restrict t f p (fun x => links (t-s) (cell s k x)) ≤
      132*pairConstant*avg t f := by
  apply condition (h.weaken l) p (by omega : s ≤ t)
  intro r
  simp_rw [cell_shift]
  rw [(bits_links _).twist]
  exact links_bound (by omega)

theorem subadd (I : Finset ℕ) (g : ℕ → ℕ → ℝ) (α C : ℝ)
    (h : ∀ i ∈ I, α*M (g i) ≤ C) :
    α*M (fun x => ∑ i ∈ I, g i x) ≤ I.card*C := by
  rw [Mass.sum,mul_sum]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h

theorem row_cond (h : OnBits b f) (p : ∀ x, 0 ≤ f x) (l : b ≤ s)
    (g : s+H^2 ≤ t) : (H:ℝ)*restrict t f p (row t s) ≤
      (s+1:ℝ)*(132*pairConstant*avg t f) := by
  have e := subadd (M := restrict t f p) (range (s+1))
    (fun k x => links (t-s) (cell s k x)) H _ (fun k _ => links_cond h p l g k)
  rw [card_range,Nat.cast_add,Nat.cast_one] at e
  exact e

theorem spine_cond (h : OnBits b f) (p : ∀ x, 0 ≤ f x) (g : 100*n+H^2 ≤ t) :
    (H:ℝ)*restrict t f p (spine t b n) ≤
      100*n*(132*pairConstant*avg t f) := by
  apply (subadd (M := restrict t f p) (range (100*n-b)) (fun j => chain t (b+j)) H
    (132*pairConstant*avg t f) (fun j l => links_cond h p (Nat.le_add_right b j)
      (by have := mem_range.mp l; omega) 0)).trans
  apply mul_le_mul_of_nonneg_right
  · rw [card_range]
    exact_mod_cast Nat.sub_le (100*n) b
  exact mul_nonneg (mul_nonneg (by norm_num) (by linarith [pair_pos])) ((avg t).nonneg p)

end
end ConjectureLab.Collatz.Synchronization
