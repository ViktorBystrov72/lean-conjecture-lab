module

public import ConjectureLab.CollatzSyncLossBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuing only the exceptional prefixes on a longer scale
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

variable {D : ℕ} {f : ℕ → ℝ}

def remain (t D : ℕ) (f : ℕ → ℝ) := avg t (fun x => f x * failure t D x)

theorem remain_le (p : ∀ x, 0 ≤ f x) (t D : ℕ) : remain t D f ≤ avg t f := by
  apply (avg t).mono
  exact fun x => mul_le_of_le_one_right (p x) (mark_le _)

theorem separate (t D : ℕ) (p : ∀ x, 0 ≤ f x) (n : ℕ) :
    remain t D f = restrict t f p (lost n D t) + remain t D (part f n D) := by
  unfold remain part
  simp only [restrict]
  rw [← Mass.plus]
  congr 1
  funext x
  conv => lhs; rw [divide n D t x]
  ring

theorem tail_le (p : ∀ x, 0 ≤ f x) (t n m D : ℕ) :
    remain t D (part (part f n D) m D) ≤ remain t D (part f m D) := by
  apply (avg t).mono
  intro x
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (p x) (mark_le _))
      (mark_nonneg _)) (mark_nonneg _)

theorem small_scale (l : 2*H^2 ≤ t) (h : t < 20000*n+H^2) (a : 0 < n) :
    (H:ℝ) ≤ rowConstant*(200*n) := by
  have e : H^2 < 20000*n := by omega
  have r : H ≤ 200*n := by nlinarith
  have g : (H:ℝ) ≤ 200*n := by exact_mod_cast r
  exact g.trans (le_mul_of_one_le_left (by positivity) row_pos)

theorem scaled (g : 2*H^2 ≤ t) (h : OnBits b f) (p : ∀ x, 0 ≤ f x)
    (a : 0 < n) (l : b ≤ 100*n) (z : D+1 ≤ 2^n) :
    (H:ℝ)*remain t D f ≤ rowConstant*(200*n)*avg t f + H*remain t D (part f (200*n) D) := by
  rcases le_or_gt (100*(200*n)+H^2) t with w|w
  · have u := loss_bound (by omega : 0 < 200*n)
      (z.trans (Nat.pow_le_pow_right (by decide) (by omega : n ≤ 200*n))) (by omega) h p w
    rw [separate t D p (200*n),mul_add]
    push_cast at u
    exact add_le_add u le_rfl
  have c := mul_le_mul_of_nonneg_left (remain_le p t D) (Nat.cast_nonneg (α := ℝ) H)
  have y := mul_le_mul_of_nonneg_right (small_scale g (by omega) a) ((avg t).nonneg p)
  apply le_add_of_le_of_nonneg (c.trans y)
  exact mul_nonneg (by positivity) ((avg t).nonneg fun x => mul_nonneg
    (part_nonneg p _ _ x) (mark_nonneg _))

end
end ConjectureLab.Collatz.Synchronization
