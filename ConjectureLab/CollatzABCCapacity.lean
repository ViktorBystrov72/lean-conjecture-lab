module

public import ConjectureLab.CollatzABCHeads
public import ConjectureLab.CollatzSparseReturns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Growth in binary length over two odd runs

An upper bound of h bits can be used even when the actual input is
below the radical cutoff. The pair of runs spends at most 301 h / 300
odd steps. Round the next bit bound down after allowing for growth.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ABC

noncomputable section

open Finset

variable {a b c x y z m n h k t u r s w v i j p q L D B H A Y R d g l e f : ℕ}

/-- A sufficiently large *upper bound* for the binary length of x. -/
def Ready (L h : ℕ) : Prop := 20000 ≤ h ∧ threshold 900 L 6 2 ≤ 2^h

theorem Ready.mono (ok : Ready L h) (le : h ≤ H) : Ready L H :=
  ⟨ok.1.trans le,ok.2.trans (Nat.pow_le_pow_right (by decide) le)⟩

set_option exponentiation.threshold 1000 in
theorem Runs.budget (f : Runs x a b j y) (S : RadicalBound 900 L)
    (ok : Ready L h) (hi : x+1 ≤ 2^h) :
    300*(a+j) ≤ 301*h := by
  have le : (2^(a+j))^900 ≤ (6*2^h)^900 * max (2*(2^h)^2) (L^900) :=
    (f.odd_pair S).trans (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hi) _)
      (max_le_max (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _)) le_rfl))
  have e := absorb (d:=300) le (Nat.two_pow_pos _) ok.2
  rw [← pow_mul,← pow_mul] at e
  have q := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp e
  omega

theorem Runs.gain (f : Runs x a b j y) :
    2^a*(y+1) ≤ 3^a*(x+1) := by
  rw [← shortcut_odd_run f.first,f.peak]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos b)) _)

theorem gain_bits (le : 2^u*(y+1) ≤ 3^u*(x+1)) (hi : x+1 ≤ 2^h) :
    (y+1)^200 ≤ 2^(200*h+117*u) := by
  have z : 3^200 ≤ (2:ℕ)^317 := by decide +kernel
  apply Nat.le_of_mul_le_mul_left (c:=2^(200*u)) _ (Nat.two_pow_pos _)
  rw [mul_comm 200 u,pow_mul,← mul_pow]
  refine (Nat.pow_le_pow_left (le.trans (Nat.mul_le_mul_left _ hi)) _).trans ?_
  rw [mul_pow,← pow_mul,mul_comm u 200,pow_mul]
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left z _)).trans_eq ?_
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add]
  congr 1
  omega

theorem round_budget (ok : Ready L h) (le : 300*u ≤ 301*h) :
    200*h+117*u ≤ 200*(1587*h/1000) := by
  have := ok.1
  omega

theorem Runs.grow (f : Runs x a b j y) (g : Runs y j c 0 z)
    (S : RadicalBound 900 L) (ok : Ready L h) (hi : x+1 ≤ 2^h) :
    z+1 ≤ 2^(1587*h/1000) := by
  have le : 2^(a+j)*(z+1) ≤ 3^(a+j)*(x+1) := by
    rw [pow_add,pow_add,mul_assoc,mul_comm (3^a),mul_assoc]
    exact (Nat.mul_le_mul_left _ g.gain).trans (by
      rw [mul_left_comm]; exact Nat.mul_le_mul_left _ f.gain)
  apply (Nat.pow_le_pow_iff_left (by decide : 200 ≠ 0)).mp
  rw [← pow_mul,mul_comm _ 200]
  exact (gain_bits le hi).trans
    (Nat.pow_le_pow_right (by decide) (round_budget ok (f.budget S ok hi)))

end
end ABC
end ConjectureLab.Collatz
