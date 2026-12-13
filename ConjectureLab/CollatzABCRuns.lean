module

public import ConjectureLab.CollatzABCPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Two odd runs with any number of intervening halvings

Both the intervening halving count and the next odd run length
satisfy the same bound after adding the first odd run length.
The argument cancels the intervening power of two exactly.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ABC

noncomputable section

open Finset

variable {a b c x y z m n h k t u r s w v i j p q L D B H A Y R d g l e f : ℕ}

/-- The initial parity word is a ones, b zeros, then j ones.
The lengths need not be maximal. -/
structure Runs (x a b j y : ℕ) : Prop where
  pos : 0 < x
  first : 2^a ∣ x+1
  peak : orbit shortcut a x = 2^b*y
  last : 2^j ∣ y+1

theorem Runs.positive (f : Runs x a b j y) : 0 < y :=
  Nat.pos_of_mul_pos_left (f.peak ▸ shortcut_positive f.pos a : 0 < 2^b*y)

theorem Runs.factors (f : Runs x a b j y) :
    ∃ w v, 0 < w ∧ 0 < v ∧ 2^a*w = x+1 ∧ 3^a*w = 2^b*y+1 ∧ 2^j*v = y+1 := by
  obtain ⟨w,ew⟩ := f.first
  obtain ⟨v,ev⟩ := f.last
  have h := shortcut_odd_run f.first
  rw [f.peak,ew,mul_left_comm (3^a)] at h
  exact ⟨w,v,Nat.pos_of_mul_pos_left (by omega : 0 < 2^a*w),
    Nat.pos_of_mul_pos_left (by omega : 0 < 2^j*v),ew.symm,
    (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) h).symm,ev.symm⟩

theorem Runs.first_gap (f : Runs x a b j y) (S : RadicalBound m L) :
    (2^(a+b))^m ≤ (6*(x+1))^m * max (2*(x+1)^2) (L^m) := by
  obtain ⟨w,v,pw,_,init,e,_⟩ := f.factors
  have z := S.spaced pw f.positive (by decide : 0 < 1) init.le (le_refl a)
    (s:=0) (t:=b) (by rw [add_zero,e]; omega) (by rw [add_zero]; exact e.le)
  rw [mul_one,pow_zero,one_mul] at z
  have pos : 0 < (x+1)^2 := by positivity
  exact z.trans (Nat.mul_le_mul_left _ (max_le_max (by omega) le_rfl))

theorem Runs.odd_pair (f : Runs x a b j y) (S : RadicalBound m L) :
    (2^(a+j))^m ≤ (6*(x+1))^m * max (2*(x+1)^2) (L^m) := by
  obtain ⟨w,v,pw,pv,init,e,h⟩ := f.factors
  have eq : 2^(b+j)*v+1 = 3^a*w+2^b := by rw [pow_add,mul_assoc,h,e]; ring
  have two := Nat.two_pow_pos b
  have z := S.spaced pw pv (Nat.two_pow_pos b) init.le (le_refl a)
    (s:=0) (t:=b+j) (by rw [add_zero]; omega) (by rw [add_zero]; omega)
  have small : 2^b ≤ (x+1)^2 :=
    ((Nat.le_mul_of_pos_right _ f.positive).trans (Nat.le_add_right _ 1)).trans
      (e.ge.trans (leading_bound pw init.le le_rfl))
  rw [show a+(b+j)=a+j+b by omega,pow_add _ (a+j),mul_pow,mul_pow (6*(x+1)),
    pow_zero,one_mul,mul_right_comm _ ((2^b)^m)] at z
  exact (Nat.le_of_mul_le_mul_right z (by positivity)).trans
    (Nat.mul_le_mul_left _ (max_le_max (by omega) le_rfl))

theorem Runs.together (f : Runs x a b j y) (S : LogInput) (pd : 0 < d)
    (hi : threshold (3*d) (cutoff (3*d)) 6 2 ≤ x+1) :
    (2^(a+max b j))^d ≤ (x+1)^(d+1) := by
  have r := S.bound (by omega : 3 ≤ 3*d)
  rcases le_total b j with le|le
  · rw [max_eq_right le]
    exact absorb (f.odd_pair r) (Nat.succ_pos _) hi
  rw [max_eq_left le]
  exact absorb (f.first_gap r) (Nat.succ_pos _) hi

end
end ABC
end ConjectureLab.Collatz
