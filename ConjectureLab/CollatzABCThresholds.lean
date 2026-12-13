module

public import ConjectureLab.CollatzABCAbsorption
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Explicit upper limits for a small valley count

Use a fixed bit budget for prefixes. For the uniform estimate
allow a vertex of size 16 p^16 anywhere along the segment.
Only the binary length of that upper bound enters the argument.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ABC

noncomputable section

open Finset

variable {a b c x y z m n h k t u r s w v i j p q L D B H A Y R d g l e f : ℕ}

def prefixLimit (n h : ℕ) : ℕ := 2^(n*2)*(4*h)^(3*n+1)

def uniformLimit (n H : ℕ) : ℕ :=
  2^(2*(n*4)+1)*(8*(H+21)*(2*(3*n+1)))^(2*(3*n+1))

theorem RadicalBound.prefix (S : RadicalBound 900 L) (rate : Rate n (3*n+1))
    (ok : Ready L h) (px : 0 < x) (hi : x+1 ≤ 2^h) (big : prefixLimit n h < t) :
    t^3 < 2^valleys t x := by
  by_contra! few
  exact big.not_ge (cancel_time (by omega) (S.duration rate ok px hi t) few)

theorem low_bits (low : y ≤ 16*p^16) (H : ℕ) :
    y+1 ≤ 2^((H+21)*(Nat.log 2 p+1)) := by
  have l := low.trans (Sparse.small_bits p)
  have e : 4+16*(Nat.log 2 p+1)+1 ≤ (H+21)*(Nat.log 2 p+1) := by
    rw [add_mul]
    omega
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide) e)
  rw [pow_succ]
  have := Nat.two_pow_pos (4+16*(Nat.log 2 p+1))
  omega

theorem RadicalBound.uniform (S : RadicalBound 900 L) (rate : Rate n (3*n+1))
    (ok : Ready L H) (px : 0 < x) (len : t+r = p) (le : s ≤ t)
    (low : orbit shortcut s x ≤ 16*p^16) (close : 2^r*x ≤ orbit shortcut t x)
    (big : uniformLimit n H < p) :
    p^3 < 2^valleys t x := by
  have pp : 0 < p := by omega
  have hi := low_bits low H
  have ge : H ≤ (H+21)*(Nat.log 2 p+1) :=
    (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by omega))
  have b := S.closed rate (ok.mono ge) px le hi close
  rw [len,← mul_assoc 8] at b
  by_contra! few
  exact big.not_ge (cancel_log pp (cancel_time pp b few) (by omega))

end
end ABC
end ConjectureLab.Collatz
