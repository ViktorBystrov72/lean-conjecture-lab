module

public import ConjectureLab.CollatzABCBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The length of two repetitions separated by arbitrary input bits

The first unscaled cofactor pays for the length of the first block.
The power of three for the middle segment and its offset enter only
through the bound on the distance and the height.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ABC

noncomputable section

open Finset

variable {a b c x y z m n h k t u r s w v i j p q L D B H A Y R d g l e f : ℕ}

variable {α β : ℤ}
open Sparse

theorem RadicalBound.links (S : RadicalBound m L) (pb : 0 < B)
    (left : Link B (A*x) (A*y) r u α) (mid : 2^g*z = 3^s*y+c)
    (right : Link B (A*z) Y t v β) :
    (2^(r+(g+t)))^m ≤ (6*(A*x+B)*cost A B g s c)^m *
      max (3^s*(A*x+B)^2+cost A B g s c) (L^m) := by
  obtain ⟨w,pw,wa,wb⟩ := unscale left
  obtain ⟨q,pq,qa,_⟩ := unscale right
  have h := bridge mid left.size right.size A
  rw [← wb,← qa,← mul_assoc,← pow_add,← mul_assoc,← pow_add,add_comm s u] at h
  have pd : 0 < cost A B g s c := by unfold cost; positivity
  have le := wa.le.trans (translation_cost left.size _).1
  exact S.spaced pw pq pd le left.count h.1 h.2

theorem cost_le (A B g s c : ℕ) (sc : s ≤ g) (hc : c ≤ 3^g) :
    cost A B g s c ≤ (A+2*B)*3^g := by
  have h : 2^g + 3^s ≤ 3^g+3^g := Nat.add_le_add
    (Nat.pow_le_pow_left (by decide) g) (Nat.pow_le_pow_right (by decide) sc)
  exact (Nat.add_le_add (Nat.mul_le_mul_left A hc) (Nat.mul_le_mul_right B h)).trans_eq
    (by ring)

end
end ABC
end ConjectureLab.Collatz
