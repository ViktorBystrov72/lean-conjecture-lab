module

public import ConjectureLab.CollatzOccupancyCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Image of a contracting prefix on a wide interval

A fixed early odd count makes the quotient identity
applicable with one target interval. The width estimate
includes a full extra ternary block for translation.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Occupancy

noncomputable section

open Finset Filter Descent Real

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M H : ℕ} {S : Finset ℕ}
variable {δ K : ℝ}

theorem Band.width (a : Band i j x) (h : i ≤ k) :
    3^oddSteps i x * (2^(k-i)+1) ≤ 2^(k-j) := by
  have b := a.short
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^j by positivity)
  have e : 2^(k-i)+1 ≤ 2^(k-i)*2 := by
    have : 0 < 2^(k-i) := by positivity
    omega
  rw [← pow_add,Nat.add_sub_of_le (by omega : j ≤ k)]
  refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e)) ?_
  have u := Nat.mul_le_mul_right (2^(k-i)) a.upper.le
  rw [← pow_add,Nat.add_sub_of_le h,pow_succ] at u
  exact (le_of_eq (by ring)).trans u

def origin (B i x : ℕ) := 3^oddSteps i x * (B/2^i)

theorem Band.place (a : Band i j x) (h : i ≤ k) (l : B ≤ x) (u : x < B+2^k) :
    origin B i x ≤ orbit shortcut i x ∧ orbit shortcut i x < origin B i x + 2^(k-j) := by
  have q := (shortcut_digit_split i x).2.2
  have m := Nat.div_le_div_right l (c := 2^i)
  have r := Nat.div_le_div_right u.le (c := 2^i)
  have z : (B+2^k)/2^i = B/2^i + 2^(k-i) := by
    have f : 2^i * 2^(k-i) = (2:ℕ)^k := by rw [← pow_add,Nat.add_sub_of_le h]
    exact (congrArg (fun w : ℕ => (B+w)/2^i) f.symm).trans (Nat.add_mul_div_left _ _ (by positivity))
  rw [z] at r
  rw [q] at m r
  constructor
  · rw [origin,Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by positivity)).mp m
  have e := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3^oddSteps i x)).mp
    (Nat.lt_succ_of_le r)
  refine e.trans_le ?_
  rw [Nat.succ_eq_add_one,add_assoc,Nat.add_mul,
    Nat.mul_comm (B/2^i),Nat.mul_comm (2^(k-i)+1)]
  exact Nat.add_le_add_left (a.width h) _

theorem Band.other (a : Band i j x) (b : Band i j y) : origin B i x = origin B i y := by
  rw [origin,origin,a.same b]

end
end Occupancy
end ConjectureLab.Collatz
