module

public import ConjectureLab.CollatzABCCapacity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An integer certificate for the growth factor

Two consecutive runs consume two factors of 2^n in the bound for
the q-th power. Take q strictly above 3n so that a logarithmic
initial bit cost can later be absorbed.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ABC

noncomputable section

open Finset

variable {a b c x y z m n h k t u r s w v i j p q L D B H A Y R d g l e f : ℕ}

def Rate (n q : ℕ) : Prop := 1587^q ≤ 2^(n*2)*1000^q

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 8192 in
theorem rate : Rate 1000 3001 := by unfold Rate; decide +kernel

theorem Rate.pay (r : Rate n q) (h : ℕ) :
    (200*(1587*h/1000))^q ≤ 2^(n*2)*(200*h)^q := by
  have le : 200*(1587*h/1000)*1000 ≤ 1587*(200*h) := by
    rw [mul_assoc,mul_left_comm 1587]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  apply Nat.le_of_mul_le_mul_right (c:=1000^q) _ (by positivity)
  rw [← mul_pow]
  refine (Nat.pow_le_pow_left le _).trans ?_
  rw [mul_pow]
  exact (Nat.mul_le_mul_right _ r).trans_eq (by ac_rfl)

theorem Rate.pay_pair (r : Rate n q) (ok : Ready L h) (le : 300*v ≤ 301*h)
    (ih : (200*(1587*h/1000)+117*u)^q ≤ 2^(n*k)*(200*(1587*h/1000))^q) :
    (200*h+117*(v+u))^q ≤ 2^(n*(k+2))*(200*h)^q := by
  have step : 200*h+117*(v+u) ≤ 200*(1587*h/1000)+117*u := by
    have := round_budget ok le
    omega
  rw [mul_add n k,pow_add,mul_assoc]
  exact ((Nat.pow_le_pow_left step _).trans ih).trans (Nat.mul_le_mul_left _ (r.pay h))

theorem Rate.pay_last (r : Rate n q) (ok : Ready L h) (le : 300*v ≤ 301*h) :
    (200*h+117*v)^q ≤ 2^(n*2)*(200*h)^q :=
  (Nat.pow_le_pow_left (round_budget ok le) _).trans (r.pay h)

end
end ABC
end ConjectureLab.Collatz
