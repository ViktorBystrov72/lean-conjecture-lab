module

public import ConjectureLab.CollatzABCRuns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform control of the next two runs after many trailing ones

For x+1 = 2^a w, a bound on the binary length of w isolates the
linear term a. Both the following run of halvings and the next run of
odd inputs have length at most a/d plus an explicit additive term.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ABC

noncomputable section

open Finset

variable {a b c x y z m n h k t u r s w v i j p q L D B H A Y R d g l e f : ℕ}

theorem Runs.next (f : Runs x a b j y) : orbit shortcut (a+b) x = y := by
  rw [shortcut_orbit_add,f.peak]
  exact orbit_shortcut_prepend_twos b 0 y

theorem Runs.climb (f : Runs x a b j y) :
    2^j * (orbit shortcut (a+b+j) x+1) = 3^j * (y+1) := by
  rw [shortcut_orbit_add,f.next]
  exact shortcut_odd_run f.last

theorem Runs.head (f : Runs x a b j y) (S : LogInput) (pd : 0 < d)
    (size : x+1 ≤ 2^(a+h)) (hi : threshold (3*d) (cutoff (3*d)) 6 2 ≤ x+1) :
    d*max b j ≤ a+(d+1)*h := by
  have l := (f.together S pd hi).trans (Nat.pow_le_pow_left size _)
  rw [← pow_mul,← pow_mul] at l
  have e := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp l
  nlinarith only [e]

theorem Runs.fixed (f : Runs x a b j y) (S : LogInput) (pd : 0 < d)
    (top : x+1 = 2^a*w) (size : w ≤ 2^h)
    (hi : threshold (3*d) (cutoff (3*d)) 6 2 ≤ 2^a) :
    d*max b j ≤ a+(d+1)*h :=
  f.head S pd (by rw [top,pow_add]; exact Nat.mul_le_mul_left _ size)
    (hi.trans (Nat.le_of_dvd (Nat.succ_pos _) f.first))

theorem Runs.mersenne (f : Runs (2^a-1) a b j y) (S : LogInput) (pd : 0 < d)
    (hi : threshold (3*d) (cutoff (3*d)) 6 2 ≤ 2^a) :
    d*max b j ≤ a := by
  have top : 2^a-1+1 = 2^a*1 := by rw [Nat.sub_add_cancel (Nat.two_pow_pos _),mul_one]
  simpa using f.fixed S pd top (by decide : 1 ≤ 2^0) hi

end
end ABC
end ConjectureLab.Collatz
