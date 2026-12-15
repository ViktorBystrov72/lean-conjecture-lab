module

public import ConjectureLab.CollatzIncrementCorrection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds for the difference between consecutive inverse corrections
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open InverseMass

def bonus (y : ℕ) : ℝ := if y%3=0 then -3 else if y%3=1 then 4 else 8

theorem bonus_eq (y : ℕ) : bonus y = 16*y - 3*(back y:ℝ) := by
  rw [bonus,back]
  split_ifs
  · have f : 16*y + 3 = 3*(16*(y/3)+1) := by omega
    have g : 16*(y:ℝ) + 3 = 3*(16*((y/3:ℕ):ℝ)+1) := by exact_mod_cast f
    push_cast
    linarith only [g]
  · have f : 16*y = 3*(4*(4*(y/3)+1))+4 := by omega
    have g : 16*(y:ℝ) = 3*(4*(4*((y/3:ℕ):ℝ)+1))+4 := by exact_mod_cast f
    push_cast
    linarith only [g]
  have f : 16*y = 3*(8*(2*(y/3)+1))+8 := by omega
  have g : 16*(y:ℝ) = 3*(8*(2*((y/3:ℕ):ℝ)+1))+8 := by exact_mod_cast f
  push_cast
  linarith only [g]

def diff (d z : ℕ) := correction (d+1) z - correction d z

theorem Pair.diff_bounds (p : Pair d t s x y z) (l : 0 < d) :
    gain s d * bonus y / 16 ≤ diff d z ∧ diff d z ≤ gain t d := by
  have a : (2:ℝ)^s*(16*x) ≤ 2^t * back y := by exact_mod_cast p.lower l
  have b : (2:ℝ)^t*y ≤ 2^s*(3*x+1) := by exact_mod_cast p.upper
  rw [diff,correction_eq p.longer,correction_eq p.shorter,score,score,pow_succ,gain,gain,
    bonus_eq]
  constructor
  · field_simp
    linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ (3:ℝ)^d by positivity)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left b (show 0 ≤ (3:ℝ)^d by positivity)]

theorem diff_odd (l : 0 < d) (o : ¬2 ∣ z) (p : Optimal d s y z) :
    gain s d * bonus y / 16 ≤ diff d z ∧ diff d z ≤ gain (time (d+1) z) d := by
  have u : ¬3 ∣ z := by
    rw [← p.path.1]; exact unit_target (by rw [p.path.2]; exact l)
  obtain ⟨x,q⟩ := opt_at (Nat.succ_pos d) u
  exact (Pair.mk o q p).diff_bounds l

end
end ConjectureLab.Collatz.Increments
