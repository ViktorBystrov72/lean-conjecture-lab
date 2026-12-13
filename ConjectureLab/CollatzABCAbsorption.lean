module

public import ConjectureLab.CollatzABCArcs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An explicit threshold for three binary logarithms

The exponent on the time variable is one more than three times
the charge per edge. A single leftover power of time absorbs
a fixed power of its bit length, with an elementary cutoff.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ABC

noncomputable section

open Finset

variable {a b c x y z m n h k t u r s w v i j p q L D B H A Y R d g l e f : ℕ}

theorem cancel_time (pp : 0 < p)
    (bound : p^(3*n+1) ≤ 2^(n*(k+j))*B^(3*n+1)) (few : 2^k ≤ p^3) :
    p ≤ 2^(n*j)*B^(3*n+1) := by
  rw [pow_succ,mul_add n,pow_add,mul_assoc, mul_comm n k,pow_mul 2 k] at bound
  apply Nat.le_of_mul_le_mul_left (c:=p^(3*n)) _ (by positivity)
  refine bound.trans (Nat.mul_le_mul_right _ ?_)
  rw [pow_mul]
  exact Nat.pow_le_pow_left few _

theorem log_power (pp : 0 < p) (pd : 0 < d) :
    (Nat.log 2 p+1)^d ≤ d^d*(2*p) := by
  let b := Nat.log 2 p+1
  let j := b/d
  have upper : b ≤ d*(j+1) := by
    have z := Nat.div_add_mod b d
    have h := Nat.mod_lt b pd
    rw [mul_add,mul_one]
    unfold j
    omega
  have le : j+1 ≤ 2^j := Nat.lt_two_pow_self
  have hb : d*j ≤ b := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have bits : 2^b ≤ 2*p := by
    rw [show b = Nat.log 2 p+1 by rfl,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ pp.ne')
  refine (Nat.pow_le_pow_left (upper.trans (Nat.mul_le_mul_left _ le)) _).trans ?_
  rw [mul_pow,← pow_mul,mul_comm j]
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide) hb).trans bits)

theorem cancel_log (pp : 0 < p)
    (bound : p ≤ 2^m*(A*(Nat.log 2 p+1))^q) (pq : 0 < q) :
    p ≤ 2^(2*m+1)*(A*(2*q))^(2*q) := by
  have h := Nat.pow_le_pow_left bound 2
  rw [mul_pow,← pow_mul,mul_comm m,← pow_mul,mul_comm q,mul_pow] at h
  have le := log_power pp (by omega : 0 < 2*q)
  apply Nat.le_of_mul_le_mul_right (c:=p) _ pp
  rw [← sq]
  refine (h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le))).trans_eq ?_
  rw [pow_succ,mul_pow]
  ring

end
end ABC
end ConjectureLab.Collatz
