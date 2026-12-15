module

public import ConjectureLab.CollatzSyncRare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential decay persists with a prescribed low binary prefix
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

variable {D : ℕ} {f : ℕ → ℝ}

theorem rare_total (n D : ℕ) : (4:ℝ)^n * avg (100*n) (rare n D) ≤ D+1 := by
  have l := (avg (100*n)).mono (score_point n D)
  rw [Mass.scale,Mass.sum _ _ (fun i x => score (100*n) (x+i))] at l
  simp only [score_sum,sum_const,card_range,nsmul_eq_mul] at l
  push_cast at l
  have e := pow_le_pow_left₀ (by positivity)
    (by norm_num : (4:ℝ)*3^100 ≤ 2^61*2^100) n
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul] at e
  have u := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (D:ℝ)+1)
  rw [← mul_div_assoc] at l
  have g := (le_div_iff₀ (by positivity)).mp l
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^(61*n)*2^(100*n))
  linarith only [u,mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ (4:ℝ)^n)]

def part (f : ℕ → ℝ) (n D x : ℕ) := f x * rare n D x

theorem part_nonneg (p : ∀ x, 0 ≤ f x) (n D x : ℕ) : 0 ≤ part f n D x :=
  mul_nonneg (p _) (mark_nonneg _)

theorem part_bound (v : ∀ x, f x ≤ 2^b) (l : 100*n ≤ t)
    (g : 2^b*(D+1) ≤ 2^n) : (2:ℝ)^n*avg t (part f n D) ≤ 1 := by
  have h := (avg t).mono (f := part f n D) (g := fun x => 2^b*rare n D x)
    (fun x => mul_le_mul_of_nonneg_right (v x) (mark_nonneg _))
  rw [Mass.scale,(rare_bits n D).avg_eq l] at h
  have a : (2:ℝ)^b*(D+1) ≤ 2^n := by exact_mod_cast g
  have e := mul_le_mul_of_nonneg_left (rare_total n D) (by positivity : 0 ≤ (2:ℝ)^b)
  have q : (4:ℝ)^n = 2^n*2^n := by rw [show (4:ℝ)=2*2 by norm_num,mul_pow]
  rw [q] at e
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^n)
  linarith only [a,e,mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^n*2^n)]

end
end ConjectureLab.Collatz.Synchronization
