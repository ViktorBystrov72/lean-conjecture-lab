module

public import ConjectureLab.CollatzTiltChernoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameters for one reduction of the number of distinct rows
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

def spread (J W : ℕ) := W*J^2
def duration (J U W : ℕ) := spread J W * U^4
def wider (J W : ℕ) := W*J^3

/-- J controls the range of valuations. U is the desired reduction factor. -/
structure Ready (J U W : ℕ) : Prop where
  large : 2^500 ≤ J
  order : J ≤ U
  width : U^10 ≤ W
  room : 300*W + duration J U W < 2^(J-2)

variable {J U : ℕ}

namespace Ready

set_option exponentiation.threshold 512

variable (h : Ready J U W)
include h

theorem big : 1000000 ≤ J := le_trans (by decide) h.large

theorem jpos : 0 < J := lt_of_lt_of_le (by decide) h.big

theorem upos : 0 < U := h.jpos.trans_le h.order

theorem below : U ≤ W :=
  (Nat.le_self_pow (by decide : 10 ≠ 0) U).trans h.width

theorem wpos : 0 < W := h.upos.trans_le h.below

theorem wbig : 2^40 ≤ W := le_trans (by decide) (h.large.trans (h.order.trans h.below))

theorem widen : W + 8*spread J W + 1 ≤ wider J W := by
  have j := h.big
  have p : W ≤ W*J^2 := Nat.le_mul_of_pos_right _ (by have := h.jpos; positivity)
  have q : W*J^2 * 10 ≤ W*J^2 * J := Nat.mul_le_mul_left _ (by omega)
  rw [wider,show W*J^3=W*J^2*J by ring,spread]
  have := h.wpos
  omega

theorem wide : 6*W ≤ wider J W := by
  rw [wider,mul_comm]
  exact Nat.mul_le_mul_left _ (le_trans (by have := h.big; omega : 6 ≤ J)
    (Nat.le_self_pow (by decide) _))

theorem wmono : W ≤ wider J W := by have := h.wide; omega

theorem steps : 0 < duration J U W := by
  have := h.jpos
  have := h.upos
  have := h.wpos
  unfold duration spread
  positivity

end Ready

end
end ConjectureLab.Collatz.Tilt
