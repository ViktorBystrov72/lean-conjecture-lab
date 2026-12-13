module

public import ConjectureLab.CollatzABCLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Cut a near return at a vertex of controlled size

Travel first to the end of the genuine segment. Its growth bounds
the size of the original start. The second arc runs from there
back to the cut. No parity assumption is made on the extra digits.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ABC

noncomputable section

open Finset

variable {a b c x y z m n h k t u r s w v i j p q L D B H A Y R d g l e f : ℕ}

theorem RadicalBound.arcs (S : RadicalBound 900 L) (rate : Rate n q)
    (ok : Ready L h) (px : 0 < x) (py : 0 < y) (hi : y+1 ≤ 2^h)
    (close : 2^r*x ≤ orbit shortcut t y)
    (time : p ≤ 2*(oddSteps s x+oddSteps t y)) :
    p^q ≤ 2^(n*(valleys s x+valleys t y+4))*(8*h)^q := by
  have top : x+1 ≤ 2^(h+oddSteps t y) :=
    (Nat.add_le_add_right ((Nat.le_mul_of_pos_left x (Nat.two_pow_pos r)).trans close)
      _).trans (orbit_bits hi t)
  have left : p^q ≤ 2^(n*(valleys s x+2))*(4*(h+oddSteps t y))^q :=
    rescale (by omega) (S.segment rate (ok.mono (by omega)) px top s)
  have right : (h+oddSteps t y)^q ≤ 2^(n*(valleys t y+2))*(2*h)^q :=
    rescale (by omega) (S.segment rate ok py hi t)
  rw [mul_pow 4] at left
  refine (left.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ right))).trans_eq ?_
  rw [show valleys s x+valleys t y+4=valleys s x+2+(valleys t y+2) by omega,
    mul_add n (valleys s x+2),pow_add,show 8*h=4*(2*h) by omega,mul_pow 4]
  ring

theorem RadicalBound.closed (S : RadicalBound 900 L) (rate : Rate n q)
    (ok : Ready L h) (px : 0 < x) (le : s ≤ t)
    (low : orbit shortcut s x+1 ≤ 2^h) (close : 2^r*x ≤ orbit shortcut t x) :
    (t+r)^q ≤ 2^(n*(valleys t x+4))*(8*h)^q := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  have time := time_close px close
  rw [shortcut_orbit_add] at close
  rw [oddSteps_add] at time
  rw [valleys_add]
  exact S.arcs rate ok px (shortcut_positive px s) low close time

end
end ABC
end ConjectureLab.Collatz
