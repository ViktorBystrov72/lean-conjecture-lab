module

public import ConjectureLab.CollatzABCDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Binary length from two nearby multiples

Use the known initial power of two in the first cofactor.
This leaves an estimate on the sum of two lengths in terms of
the input size and the distance between the multiples.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ABC

noncomputable section

open Finset

variable {a b c x y z m n h k t u r s w v i j p q L D B H A Y R d g l e f : ℕ}

theorem leading_bound (pw : 0 < w) (start : 2^r*w ≤ x) (count : u ≤ r) :
    3^u*w ≤ x^2 := by
  have f : 3^u ≤ (2^r)^2 := by
    rw [← pow_mul,mul_comm r,pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 3) count).trans
      (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _)
  have h : w ≤ w^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ pw
  exact (Nat.mul_le_mul f h).trans (by rw [← mul_pow]; exact Nat.pow_le_pow_left start _)

theorem RadicalBound.spaced (S : RadicalBound m L)
    (pw : 0 < w) (pv : 0 < v) (pd : 0 < D)
    (start : 2^r*w ≤ x) (count : u ≤ r)
    (a : 2^t*v ≤ 3^(u+s)*w+D) (b : 3^(u+s)*w ≤ 2^t*v+D) :
    (2^(r+t))^m ≤ (6*x*D)^m * max (3^s*x^2+D) (L^m) := by
  have le : 3^(u+s)*w ≤ 3^s*x^2 := by
    rw [add_comm u,pow_add,mul_assoc]
    exact Nat.mul_le_mul_left _ (leading_bound pw start count)
  have e : 2^r*(6*w*D) ≤ 6*x*D :=
    (le_of_eq (by ring : 2^r*(6*w*D)=6*(2^r*w)*D)).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ start))
  rw [pow_add,mul_pow]
  refine (Nat.mul_le_mul_left _ (S.powers pw pv pd a b)).trans ?_
  rw [← mul_assoc,← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left e _)
    (max_le_max (Nat.add_le_add_right le _) le_rfl)

/-- A sufficient explicit starting size to absorb all constants. -/
def threshold (m L A B : ℕ) : ℕ := A^m * max B (L^m)

theorem absorb (le : (2^t)^(3*d) ≤ (A*x)^(3*d) * max (B*x^2) (L^(3*d)))
    (px : 0 < x) (large : threshold (3*d) L A B ≤ x) :
    (2^t)^d ≤ x^(d+1) := by
  have f : max (B*x^2) (L^(3*d)) ≤ max B (L^(3*d)) * x^2 := by
    apply max_le
    · exact Nat.mul_le_mul_right _ (le_max_left _ _)
    · exact (le_max_right _ _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
  rw [← pow_mul,mul_comm d 3]
  calc
    _ ≤ _ := le
    _ ≤ _ := Nat.mul_le_mul_left _ f
    _ = threshold (3*d) L A B * x^(3*d) * x^2 := by rw [threshold,mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ large)
    _ = _ := by ring

end
end ABC
end ConjectureLab.Collatz
