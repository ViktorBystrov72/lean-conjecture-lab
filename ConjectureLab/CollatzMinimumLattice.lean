module

public import ConjectureLab.CollatzMinimumSwitch
public import ConjectureLab.CollatzClockPacking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Packing visits to one odd target

The log of the minimum measured against a lower rational
approximation to log₂ 3 is increasing. At equal odd targets
the values differ by an integer multiple of log 2.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Minima

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

def drift (a b d : ℕ) : ℝ :=
  b * log (normalized d) + (b * log 3 - a * log 2) * d

theorem drift_zero (a b : ℕ) : drift a b 0 = 0 := by simp [drift,normalized_zero]

theorem drift_strict (p : 0 < b) (l : 2^a ≤ (3:ℕ)^b) :
    StrictMono (drift a b) := by
  have u := log_le_log (by positivity : (0:ℝ) < 2^a)
    (show (2:ℝ)^a ≤ 3^b by exact_mod_cast l)
  rw [log_pow,log_pow] at u
  intro i j h
  exact add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_left (log_lt_log (normalized_pos i) (normalized_strict h))
      (by positivity)) (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.le) (sub_nonneg.mpr u))

theorem drift_read (a b d : ℕ) :
    drift a b d = (b * (time d:ℝ) - a * (d:ℝ)) * log 2 + b * log (target d) := by
  have := target_pos d
  rw [drift,normalized,bottom_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow]
  ring

theorem drift_sep (p : 0 < b) (l : 2^a ≤ (3:ℕ)^b) (h : i < j)
    (e : target i = target j) :
    log 2 ≤ drift a b j - drift a b i := by
  have c : 0 < log 2 := log_pos (by norm_num)
  have r : drift a b j - drift a b i =
      (((b*time j + a*i:ℕ):ℝ) - ((b*time i + a*j:ℕ):ℝ)) * log 2 := by
    rw [drift_read,drift_read,e]
    push_cast
    ring
  have t := sub_pos.mpr (drift_strict p l h)
  rw [r] at t ⊢
  have v : b*time i + a*j < b*time j + a*i := by
    exact_mod_cast sub_pos.mp (pos_of_mul_pos_left t c.le)
  have w : ((b*time i + a*j:ℕ):ℝ) + 1 ≤ ((b*time j + a*i:ℕ):ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt v
  exact le_mul_of_one_le_left c.le (by linarith only [w])

theorem visit_bound (p : 0 < b) (l : 2^a ≤ (3:ℕ)^b) (N D y : ℕ) :
    (((visits N D y).card:ℝ)-1) * log 2 ≤ drift a b D - drift a b (min N D) := by
  have f := (drift_strict p l).monotone
  have lo (i) (m : i ∈ visits N D y) : drift a b (min N D) ≤ drift a b i :=
    f ((min_le_left _ _).trans (visits_mem.mp m).1)
  have hi (i) (m : i ∈ visits N D y) : drift a b i ≤ drift a b D :=
    f (visits_mem.mp m).2.1.le
  apply Or.resolve_right (Periods.Packing.spaced (x := drift a b)
    (sub_nonneg.mpr (f (min_le_right _ _))) ?_ ?_) (not_le.mpr (log_pos (by norm_num)))
  · intro i u j v
    rw [abs_le]
    constructor <;> linarith only [lo i u,lo j v,hi i u,hi j v]
  intro i u j v ne
  have e := (visits_mem.mp u).2.2.trans (visits_mem.mp v).2.2.symm
  rcases ne.lt_or_gt with h|h
  · rw [abs_sub_comm]
    exact (drift_sep p l h e).trans (le_abs_self _)
  exact (drift_sep p l h e.symm).trans (le_abs_self _)

end
end Minima
end ConjectureLab.Collatz
