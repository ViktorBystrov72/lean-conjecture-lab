module

public import ConjectureLab.CollatzSyncCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Charging a failed block to one missed path at many distinct times
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

open Fusion (Run)
variable {D : ℕ}

def rare (n D x : ℕ) := mark (¬Good n D x)

def lost (n D t x : ℕ) := mark (Good n D x ∧ ¬Run t x D)

theorem divide (n D t x : ℕ) :
    failure t D x = lost n D t x + rare n D x * failure t D x := by
  unfold failure lost rare mark
  split_ifs <;> first | tauto | norm_num

theorem missed (h : ¬Run t x D) (b : ℕ) : ∃ i ≤ D, base t b x ≠ label t 0 (x+i) := by
  by_contra! e
  apply h
  intro i g
  have p := e 0 (Nat.zero_le D)
  rw [add_zero] at p
  exact meet_label.mpr (p.symm.trans (e i g))

theorem loss (p : 0 < n) (d : D+1 ≤ 2^n) (l : 2*b ≤ n) (c : 100*n ≤ t) (x : ℕ) :
    (n:ℝ)*lost n D t x ≤ (n:ℝ)*spine t b n x + 2*rows t b n x := by
  unfold lost
  have z := rows_nonneg t b n x
  by_cases e : Good n D x ∧ ¬Run t x D
  · rw [yes e,mul_one]
    rcases le_or_gt 1 (spine t b n x) with h|h
    · exact le_add_of_le_of_nonneg (le_mul_of_one_le_right (by positivity) h)
        (mul_nonneg (by norm_num) z)
    obtain ⟨i,f,a⟩ := missed e.2 b
    have w := many_visits p (Nat.succ_le_succ f |>.trans d) (e.1 i f)
    have q := visits_charge h (by omega) c a
    have k : (2:ℝ)*b ≤ n := by exact_mod_cast l
    have r : (n:ℝ) < visits (100*n) x i := by exact_mod_cast w
    linarith only [q,k,r,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (spine_nonneg t b n x)]
  rw [no e,mul_zero]
  exact add_nonneg (mul_nonneg (by positivity) (spine_nonneg _ _ _ _))
    (mul_nonneg (by norm_num) z)

end
end ConjectureLab.Collatz.Synchronization
