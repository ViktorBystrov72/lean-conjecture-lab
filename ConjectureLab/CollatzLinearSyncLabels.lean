module

public import ConjectureLab.CollatzLinearSyncVisits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A deterministic upper bound for the number of surviving labels
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearSync

open Finset Partners Real Synchronization Tilt
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W D J M : ℕ}

def count (t D x : ℕ) : ℝ := (starts t D x).card

theorem good_count (a : 0 < n) (l : b ≤ n) (h : 100*(2*n) ≤ t)
    (v : D+1 ≤ 2^n) (g : Good (2*n) D x) :
    (n:ℝ)*count t D x ≤ 200*n+130*rows t b (2*n) x := by
  have e : ∀ P ∈ starts t D x, (n:ℝ) ≤ frequency t b (2*n) x P := by
    intro P e
    obtain ⟨i,k,rfl⟩ := mem_image.mp e
    have c : i ≤ D := Nat.le_of_lt_succ (mem_range.mp k)
    have w := many_visits (by omega : 0 < 2*n)
      ((Nat.succ_le_succ c).trans (v.trans
        (Nat.pow_le_pow_right (by decide) (by omega)))) (g i c)
    have u := frequency_bound (by omega : b ≤ 100*(2*n)) h i x
    have j : (n:ℝ)+b ≤ visits (100*(2*n)) x i :=
      by exact_mod_cast (show n+b ≤ visits (100*(2*n)) x i by omega)
    linarith only [u,j]
  have r := (sum_le_sum e).trans (frequency_sum _ _ _ _ _)
  rw [sum_const,nsmul_eq_mul,mul_comm] at r
  unfold count
  push_cast at r
  linarith only [r]

theorem label_count (a : 0 < n) (l : b ≤ n) (h : 100*(2*n) ≤ t) (v : D+1 ≤ 2^n)
    (x : ℕ) : (n:ℝ)*count t D x ≤
    200*n+130*rows t b (2*n) x+(n*2^n)*rare (2*n) D x := by
  by_cases g : Good (2*n) D x
  · exact (good_count a l h v g).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (mark_nonneg _)))
  rw [rare,yes g,mul_one]
  have u : count t D x ≤ 2^n := by
    unfold count
    exact_mod_cast (show (starts t D x).card ≤ 2^n from
      card_image_le.trans ((card_range _).le.trans v))
  exact (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg _)).trans
    (le_add_of_nonneg_left (add_nonneg (by positivity)
      (mul_nonneg (by norm_num) (rows_nonneg _ _ _ _))))

end
end ConjectureLab.Collatz.LinearSync
