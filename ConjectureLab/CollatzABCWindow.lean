module

public import ConjectureLab.CollatzABCSeparated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A single scale for two translated powers and their intervening word

The common denominator and the two shifts are at most B. Charge
a factor of B twice and a factor of three per intervening bit.
The final threshold depends only on the precision parameter.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ABC

noncomputable section

open Finset

variable {a b c x y z m n h k t u r s w v i j p q L D B H A Y R d g l e f : ℕ}

variable {α β : ℤ}
open Sparse

def budget (x B g : ℕ) : ℕ := B^2*3^g*(x+1)

theorem budget_pos (pb : 0 < B) (g x : ℕ) : 0 < budget x B g := by
  unfold budget
  positivity

theorem budget_bounds (le : A ≤ B) (pb : 0 < B) (x : ℕ)
    (sc : s ≤ g) (hc : c ≤ 3^g) :
    6*(A*x+B)*cost A B g s c ≤ 18*budget x B g ∧
    3^s*(A*x+B)^2+cost A B g s c ≤ 4*(budget x B g)^2 := by
  have r : A*x+B ≤ B*(x+1) := by
    rw [mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _
  have d : cost A B g s c ≤ 3*B*3^g :=
    (cost_le _ _ _ _ _ sc hc).trans (Nat.mul_le_mul_right _ (by omega))
  have bg : B*3^g ≤ budget x B g :=
    (Nat.mul_le_mul_right _ (Nat.le_pow (by decide : 0 < 2))).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have small : cost A B g s c ≤ 3*(budget x B g)^2 := by
    rw [mul_assoc] at d
    exact d.trans (Nat.mul_le_mul_left _ (bg.trans (Nat.le_pow (by decide : 0 < 2))))
  have b : 3^s ≤ B^2*(3^g)^2 := by
    rw [← pow_mul 3]
    exact (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : s ≤ g*2)).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  have m : 3^s*(A*x+B)^2 ≤ (budget x B g)^2 :=
    (Nat.mul_le_mul b (Nat.pow_le_pow_left r 2)).trans_eq (by rw [budget]; ring)
  exact ⟨(Nat.mul_le_mul (Nat.mul_le_mul_left 6 r) d).trans_eq (by rw [budget]; ring),
    by omega⟩

theorem RadicalBound.window (S : RadicalBound m L) (le : A ≤ B) (pb : 0 < B)
    (left : Link B (A*x) (A*y) r u α) (mid : 2^g*z = 3^s*y+c)
    (right : Link B (A*z) Y t v β) (sc : s ≤ g) (hc : c ≤ 3^g) :
    (2^(r+(g+t)))^m ≤ (18*budget x B g)^m * max (4*(budget x B g)^2) (L^m) := by
  obtain ⟨a,b⟩ := budget_bounds le pb x sc hc
  exact (S.links pb left mid right).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_left a _) (max_le_max b le_rfl))

end
end ABC
end ConjectureLab.Collatz
