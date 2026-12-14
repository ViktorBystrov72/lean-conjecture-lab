module

public import ConjectureLab.CollatzABCValleys
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Pass from odd counts to time

Every halving consumes a bit. An odd step can at most double the
current value. The same bounds control any extra deletions needed
to get back down to the starting value.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ABC

noncomputable section

open Finset

variable {a b c x y z m n h k t u r s w v i j p q L D B H A Y R d g l e f : ℕ}

theorem rescale (le : 200*v ≤ i*w) (bound : w^q ≤ B*(200*h)^q) :
    v^q ≤ B*(i*h)^q := by
  apply Nat.le_of_mul_le_mul_left (c:=200^q) _ (by positivity)
  rw [← mul_pow]
  refine (Nat.pow_le_pow_left le _).trans ?_
  rw [mul_pow]
  refine (Nat.mul_le_mul_left _ bound).trans_eq ?_
  rw [mul_pow,mul_pow]
  ring

theorem orbit_bits (hi : x+1 ≤ 2^h) (t : ℕ) :
    orbit shortcut t x+1 ≤ 2^(h+oddSteps t x) := by
  induction t generalizing x h with
  | zero => simpa [orbit,oddSteps] using hi
  | succ t ih =>
    rw [orbit,oddSteps,add_comm (oddSteps t _),← add_assoc]
    apply ih
    rw [pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_right _ hi)
    rw [shortcut]
    split <;> norm_num <;> omega

theorem time_bits (px : 0 < x) (hi : x+1 ≤ 2^h) (t : ℕ) :
    t ≤ 2*oddSteps t x+h := by
  have l := CycleRows.slope_cap t x
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_add,pow_mul]
  exact ((Nat.le_mul_of_pos_right _ (shortcut_positive px t)).trans l).trans
    (Nat.mul_le_mul_left _ (by omega))

theorem time_close (px : 0 < x) (close : 2^r*x ≤ orbit shortcut t x) :
    t+r ≤ 2*oddSteps t x := by
  have l := (Nat.mul_le_mul_left (2^t) close).trans (CycleRows.slope_cap t x)
  rw [← mul_assoc,← pow_add] at l
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_mul]
  exact Nat.le_of_mul_le_mul_right l px

theorem RadicalBound.duration (S : RadicalBound 900 L) (r : Rate n q)
    (ok : Ready L h) (px : 0 < x) (hi : x+1 ≤ 2^h) (t : ℕ) :
    t^q ≤ 2^(n*(valleys t x+2))*(4*h)^q :=
  rescale (by have := time_bits px hi t; omega) (S.segment r ok px hi t)

end
end ABC
end ConjectureLab.Collatz
