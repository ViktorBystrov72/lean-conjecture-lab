module

public import ConjectureLab.CollatzSyncRemainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paying for all exceptional scales with a convergent geometric estimate
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

variable {D : ℕ} {f : ℕ → ℝ}

theorem square_le_exp (n : ℕ) : (n:ℝ)^2 ≤ 2*2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    by_cases small : n < 3
    · rcases (by omega : n=0 ∨ n=1 ∨ n=2) with rfl|rfl|rfl <;> norm_num
    have v : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    rw [pow_succ (2:ℝ) n]
    push_cast
    nlinarith

theorem prepaid (v : ∀ x, f x ≤ 2^b) (p : ∀ x, 0 ≤ f x) (l : 100*n ≤ t)
    (d : 2^b*(D+1) ≤ 2^n) :
    (n:ℝ)*(rowConstant*(200*n)*avg t (part f n D)) ≤ 400*rowConstant := by
  have w := mul_le_mul_of_nonneg_right (square_le_exp n) ((avg t).nonneg (part_nonneg p n D))
  have e : (n:ℝ)^2*avg t (part f n D) ≤ 2 := by
    linarith only [w,part_bound v l d]
  linarith only [mul_le_mul_of_nonneg_left e (by linarith [row_pos] : 0 ≤ rowConstant)]

theorem rare_mass {n : ℕ} (g : 2*H^2 ≤ t) (h : OnBits b f) (p : ∀ x, 0 ≤ f x)
    (v : ∀ x, f x ≤ 2^b) (a : 0 < n) (u : b ≤ 100*n)
    (l : 100*n ≤ t) (d : 2^b*(D+1) ≤ 2^n) (k : ℕ) (room : t ≤ 100*n+k) :
    (n:ℝ)*(H*remain t D (part f n D)) ≤ 800*rowConstant := by
  have z : D+1 ≤ 2^n := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans d
  have e := prepaid v p l d
  rcases le_or_gt (20000*n) t with r|r
  · have w : OnBits (100*n) (part f n D) := (h.weaken u).prod (rare_bits _ _)
    have q := scaled g w (part_nonneg p n D) a le_rfl z
    have y := tail_le p t n (200*n) D
    have i := rare_mass g h p v (by omega : 0 < 200*n) (by omega) (by omega)
      (d.trans (Nat.pow_le_pow_right (by decide) (by omega : n ≤ 200*n))) (k-1) (by omega)
    push_cast at i
    linarith only [e,i,row_pos,mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ (n:ℝ)*H)]
  have q := mul_le_mul_of_nonneg_left (remain_le (part_nonneg p n D) t D)
    (Nat.cast_nonneg (α := ℝ) H)
  have y := mul_le_mul_of_nonneg_right (small_scale g (by omega) a)
    ((avg t).nonneg (part_nonneg p n D))
  exact (mul_le_mul_of_nonneg_left (q.trans y) (Nat.cast_nonneg (α := ℝ) n)).trans
    (by linarith only [e,row_pos])
termination_by k
decreasing_by omega

end
end ConjectureLab.Collatz.Synchronization
