module

public import ConjectureLab.CollatzContactCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# How long a candidate must keep winning

The smallest binary exponent giving a positive gap at odd count k
is at most 2k. Larger binary exponents only make the test easier.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Contacts

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Minima Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

open Markers

theorem cheaper (a : b ≤ p) (e : 3^k < 2^b) (u : k*2^b ≤ x*gap b k) :
    k*2^p ≤ x*gap p k := by
  have t := Nat.pow_le_pow_right (n := 2) (by decide) a
  have l : k ≤ x := Nat.le_of_mul_le_mul_right
    (u.trans (Nat.mul_le_mul_left x (Nat.sub_le _ _))) (Nat.two_pow_pos b)
  have s : gap b k + 3^k = 2^b := Nat.sub_add_cancel e.le
  have z : gap p k + 3^k = 2^p := Nat.sub_add_cancel (e.le.trans t)
  obtain ⟨v,w⟩ := Nat.exists_eq_add_of_le t
  have m : gap p k = gap b k + v := by omega
  rw [m,w,mul_add,mul_add]
  exact Nat.add_le_add u (Nat.mul_le_mul_right v l)

theorem twice (p : 0 < k) : 3^k < 2^(2*k) := by
  rw [pow_mul]
  exact Nat.pow_lt_pow_left (by decide) p.ne'

theorem separated_iff : Separated x j ↔
    ∀ k, 0 < k → k ≤ j → ∀ b ≤ 2*k, 3^k < 2^b → k*2^b ≤ x*gap b k := by
  refine ⟨fun f k e l b _ z => f k e l b z,?_⟩
  intro f k p l b e
  rcases le_or_gt b (2*k) with a|a
  · exact f _ p l _ a e
  exact cheaper a.le (twice p) (f _ p l _ le_rfl (twice p))

theorem separated_of_cap (h : ∀ k ≤ j, ∀ b ≤ 2*k, 3^k < 2^b → 3*(cap b k+1) ≤ x) :
    Separated x j := by
  apply separated_iff.mpr
  intro k _ l b a e
  have g : 0 < gap b k := Nat.sub_pos_of_lt e
  have t := h _ l _ a e
  have v : k*2^b < (cap b k+1)*(3*gap b k) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self (cap b k))
  rw [mul_left_comm,← mul_assoc] at v
  exact v.le.trans (Nat.mul_le_mul_right _ t)

theorem polynomial (h : 18*(2*j)^16 + 3 ≤ x) : Separated x j := by
  apply separated_of_cap
  intro k l b a e
  have v := (cap_bound e).trans (Nat.mul_le_mul_left 6
    (Nat.pow_le_pow_left (show b ≤ 2*j by omega) 16))
  omega

set_option exponentiation.threshold 3000 in
theorem finite (h : 297*(2*j)^5 ≤ (x-3)^2) (p : 3 ≤ x)
    (l : j < 2^2048) : Separated x j := by
  apply separated_of_cap
  intro k u b a e
  have z : b < 2^2049 := by rw [pow_succ' _ 2048]; omega
  have v := (finite_cap e z).trans (Nat.mul_le_mul_left 33
    (Nat.pow_le_pow_left (show b ≤ 2*j by omega) 5))
  have g : 3*cap b k ≤ x-3 := by
    by_contra! lt
    have c := Nat.pow_lt_pow_left lt (by decide : 2 ≠ 0)
    rw [mul_pow] at c
    norm_num at c
    omega
  omega

end
end Contacts
end ConjectureLab.Collatz
