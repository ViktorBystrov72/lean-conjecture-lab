module

public import ConjectureLab.CollatzABCCopies
public import ConjectureLab.CollatzSparsePowers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Two translated maps with an arbitrary segment between them

The middle segment is represented by its length, odd count and
affine offset. Only its contribution to the difference of two
absolute values will be needed. The translations can be negative.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ABC

noncomputable section

open Finset

variable {a b c x y z m n h k t u r s w v i j p q L D B H A Y R d g l e f : ℕ}

variable {α β : ℤ}
open Sparse

theorem unscale (e : Link B x y r u α) :
    ∃ w : ℕ, 0 < w ∧ 2^r*w = ((x:ℤ)+α).natAbs ∧ 3^u*w = ((y:ℤ)+α).natAbs := by
  have dv : 2^r ∣ 3^u*((x:ℤ)+α).natAbs := ⟨_,e.abs.symm⟩
  have cp := ((show Nat.Coprime 2 3 by decide).pow_left r).pow_right u
  obtain ⟨w,d⟩ := cp.dvd_of_dvd_mul_left dv
  have pos := Int.natAbs_pos.mpr e.nz
  have a := e.abs
  rw [d,mul_left_comm (3^u)] at a
  rw [d] at pos
  exact ⟨w,Nat.pos_of_mul_pos_left pos,d.symm,
    (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) a).symm⟩

theorem translation_cost (size : α.natAbs ≤ B) (x : ℕ) :
    ((x:ℤ)+α).natAbs ≤ x+B ∧ x ≤ ((x:ℤ)+α).natAbs+B := by
  have a := Int.natAbs_add_le (x:ℤ) α
  have b := Int.natAbs_sub_le ((x:ℤ)+α) α
  rw [add_sub_cancel_right] at b
  omega

def cost (A B g s c : ℕ) : ℕ := A*c + (2^g+3^s)*B

theorem bridge (eq : 2^g*z = 3^s*y+c) (a : α.natAbs ≤ B) (b : β.natAbs ≤ B) (A : ℕ) :
    2^g*((↑(A*z:ℕ):ℤ)+β).natAbs ≤ 3^s*((↑(A*y:ℕ):ℤ)+α).natAbs + cost A B g s c ∧
    3^s*((↑(A*y:ℕ):ℤ)+α).natAbs ≤ 2^g*((↑(A*z:ℕ):ℤ)+β).natAbs + cost A B g s c := by
  have e : 2^g*(A*z) = 3^s*(A*y)+A*c := by
    rw [mul_left_comm (2^g),eq,mul_add,mul_left_comm A]
  obtain ⟨a₁,a₂⟩ := translation_cost a (A*y)
  obtain ⟨b₁,b₂⟩ := translation_cost b (A*z)
  unfold cost
  constructor
  · nlinarith only [e,Nat.mul_le_mul_left (2^g) b₁,Nat.mul_le_mul_left (3^s) a₂]
  · nlinarith only [e,Nat.mul_le_mul_left (2^g) b₂,Nat.mul_le_mul_left (3^s) a₁,Nat.zero_le (A*c)]

end
end ABC
end ConjectureLab.Collatz
