module

public import ConjectureLab.CollatzGapLevel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# After accounting for the initial distance the normalized gap is uniformly bounded
-/

@[expose] public section
namespace ConjectureLab.Collatz.SparseGap

open Sparse Filter Finset

noncomputable section

variable {d i x y b : ℕ}

theorem scaled (u : oddSteps i x ≤ d) (v : oddSteps i y ≤ d) :
    2^i*(2*distance d i x y) ≤ 3^d*(2*Nat.dist x y + 2^i) := by
  induction i with
  | zero =>
    rw [initial,pow_zero,one_mul,mul_add,mul_one,mul_left_comm]
    exact Nat.le_add_right _ _
  | succ i ih =>
    have a := Nat.mul_le_mul_left (2^i) (contract u v)
    have l := ih ((oddSteps_mono (Nat.le_succ i) _).trans u)
      ((oddSteps_mono (Nat.le_succ i) _).trans v)
    rw [pow_succ]
    linarith only [a,l]

theorem short (u : oddSteps i x ≤ d) (v : oddSteps i y ≤ d)
    (h : 2*Nat.dist x y ≤ 2^i) : distance d i x y ≤ 3^d := by
  have a := (scaled u v).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right h (2^i)))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^i*2 by positivity)
  rw [mul_assoc]
  exact a.trans_eq (by ring)

theorem stays_short (u : oddSteps i x ≤ d) (v : oddSteps i y ≤ d)
    (l : b ≤ i) (a : distance d b x y ≤ 3^d) : distance d i x y ≤ 3^d := by
  induction i, l using Nat.le_induction with
  | base => exact a
  | succ i _ ih =>
    have r := ih ((oddSteps_mono (Nat.le_succ i) _).trans u)
      ((oddSteps_mono (Nat.le_succ i) _).trans v)
    have g := contract u v
    omega

theorem near (u : oddSteps i x ≤ d) (v : oddSteps i y ≤ d)
    (h : Nat.dist x y ≤ 1) : distance d i x y ≤ 3^d := by
  apply stays_short u v (Nat.zero_le i)
  rw [initial]
  exact (Nat.mul_le_mul_left _ h).trans_eq (mul_one _)

end
end ConjectureLab.Collatz.SparseGap
