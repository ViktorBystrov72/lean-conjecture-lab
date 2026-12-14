module

public import ConjectureLab.CollatzSparseDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Repeated affine maps with bounded shifts

A link contracts to a single division after translation by a fixed
integer. Exclude a start at the fixed point, where the equation
would give no information about the possible length.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Sparse

noncomputable section

open Filter Finset

variable {k d t x u y s h D B m n p N : ℕ}
variable {z H r w l q : ℕ} {a b : ℤ}

structure Link (B x y t u : ℕ) (a : ℤ) : Prop where
  pos : 0 < x
  next : 0 < y
  count : u ≤ t
  size : a.natAbs ≤ B
  nz : (x:ℤ)+a ≠ 0
  eq : (2:ℤ)^t * (y+a) = 3^u * (x+a)

theorem Link.abs (e : Link B x y t u a) :
    2^t * ((y:ℤ)+a).natAbs = 3^u * ((x:ℤ)+a).natAbs := by
  have l := congrArg Int.natAbs e.eq
  simpa only [Int.natAbs_mul,Int.natAbs_pow,show Int.natAbs 2 = 2 by rfl,
    show Int.natAbs 3 = 3 by rfl] using l

theorem Link.time (e : Link B x y t u a) : 2^t ≤ x+B := by
  have d : 2^t ∣ 3^u * ((x:ℤ)+a).natAbs := ⟨_,e.abs.symm⟩
  have cp : Nat.Coprime (2^t) (3^u) := ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  have l := Nat.le_of_dvd (Int.natAbs_pos.mpr e.nz) (cp.dvd_of_dvd_mul_left d)
  exact l.trans ((Int.natAbs_add_le _ _).trans (by
    rw [Int.natAbs_natCast]
    exact Nat.add_le_add_left e.size _))

theorem Link.growth (e : Link B x y t u a) : 2^t*y ≤ (B+1)^2 * (3^u*x) := by
  have q : y ≤ ((y:ℤ)+a).natAbs + B := by have := e.size; omega
  have r : ((x:ℤ)+a).natAbs ≤ x+B := by have := e.size; omega
  have low : x+B ≤ (B+1)*x := by nlinarith only [Nat.mul_le_mul_left B e.pos]
  have upper := (Nat.mul_le_mul_left (3^u) r).trans (Nat.mul_le_mul_left _ low)
  have w := (e.time.trans low).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 3) (n:=u)))
  have t1 := Nat.mul_le_mul_left (2^t) q
  rw [Nat.mul_add,e.abs] at t1
  exact t1.trans ((Nat.add_le_add upper (Nat.mul_le_mul_right _ w)).trans_eq (by ring))

theorem Link.bounded (e : Link B x y t u a) (lo : x ≤ H) :
    t ≤ H+B ∧ y ≤ (B+1)^2 * (3^(H+B)*H) := by
  have le : t ≤ H+B :=
    (Nat.lt_two_pow_self.trans_le (e.time.trans (Nat.add_le_add_right lo _))).le
  have d := Nat.le_mul_of_pos_left y (Nat.two_pow_pos t)
  exact ⟨le,(d.trans e.growth).trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (e.count.trans le)) lo))⟩

end
end Sparse
end ConjectureLab.Collatz
