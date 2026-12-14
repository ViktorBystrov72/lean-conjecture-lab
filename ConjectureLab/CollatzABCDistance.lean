module

public import ConjectureLab.CollatzABCPrimitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A bound on two nearby multiples of coprime powers

The powers of two and three can both vary. The estimate retains the
radical of the product of the cofactors until the last cancellation.
If the multiples coincide the estimate follows by divisibility alone.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ABC

noncomputable section

open Finset

variable {a b c x y z m n h k t u r s w v i j p q L D B H : ℕ}

theorem RadicalBound.increase (f : RadicalBound m L) (px : 0 < x) (pw : 0 < w)
    (lt : x < y) (prod : x*y = 2^t*3^u*w) (distance : y ≤ x+D) :
    y^m ≤ (6*rad w*D)^m * max y (L^m) := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le lt.le
  exact (f.difference px (by omega : 0 < h) pw rfl prod).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _))

theorem RadicalBound.near (f : RadicalBound m L) (px : 0 < x) (py : 0 < y)
    (pw : 0 < w) (ne : x ≠ y) (prod : x*y = 2^t*3^u*w)
    (a : x ≤ y+D) (b : y ≤ x+D) :
    (max x y)^m ≤ (6*rad w*D)^m * max (max x y) (L^m) := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · rw [max_eq_right lt.le]
    exact f.increase px pw lt prod b
  · rw [max_eq_left gt.le]
    exact f.increase py pw gt ((mul_comm y x).trans prod) a

theorem RadicalBound.powers (f : RadicalBound m L) (pw : 0 < w) (pv : 0 < v)
    (pd : 0 < D) (a : 2^t*v ≤ 3^u*w+D) (b : 3^u*w ≤ 2^t*v+D) :
    (2^t)^m ≤ (6*w*D)^m * max (3^u*w+D) (L^m) := by
  by_cases e : 2^t*v = 3^u*w
  · have d : 2^t ∣ 3^u*w := ⟨v,e.symm⟩
    have cp := ((show Nat.Coprime 2 3 by decide).pow_left t).pow_right u
    have h := Nat.le_of_dvd pw (cp.dvd_of_dvd_mul_left d)
    have le : 2^t ≤ 6*w*D := h.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 6)).trans
      (Nat.le_mul_of_pos_right _ pd))
    exact (Nat.pow_le_pow_left le _).trans (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le
      (by positivity : 0 < 3^u*w+D) (le_max_left _ _)))
  have step := f.near (by positivity) (by positivity) (Nat.mul_pos pw pv) e
    (t:=t) (u:=u) (by ring) a b
  have size : max (2^t*v) (3^u*w) ≤ 3^u*w+D := max_le a (by omega)
  have c := (Nat.pow_le_pow_left (le_max_left _ _) m).trans step
  have b₁ : 6*rad (w*v)*D ≤ 6*w*D*v :=
    (Nat.mul_le_mul_right D (Nat.mul_le_mul_left 6 (rad_le (Nat.mul_pos pw pv)))).trans_eq
      (by ring)
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (n:=m) pv)
  rw [← mul_pow]
  exact (c.trans (Nat.mul_le_mul (Nat.pow_le_pow_left b₁ _) (max_le_max size le_rfl))).trans_eq
    (by rw [mul_pow _ v]; ring)

end
end ABC
end ConjectureLab.Collatz
