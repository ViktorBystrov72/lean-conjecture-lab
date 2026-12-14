module

public import ConjectureLab.CollatzResidueAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Two triples of representatives in a binary period
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ResidueBounds

noncomputable section

open Finset Filter Partners Savings InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

/-- Normalized reciprocal weight on the numbers coprime to three. -/
def weight (p v : ℕ) : ℝ := if 3 ∣ v then 0 else p / ((v:ℝ)-2)

theorem weight_le (b : 262144 ≤ p) (l : 6 ≤ d) (u : d*p ≤ v) :
    weight p v ≤ (10001/10000) / d := by
  rw [weight]
  split
  · positivity
  have a : (262144:ℝ) ≤ p := by exact_mod_cast b
  have f : (6:ℝ) ≤ d := by exact_mod_cast l
  have c : (d:ℝ)*p ≤ v := by exact_mod_cast u
  have g : (1572864:ℝ) ≤ (d:ℝ)*p :=
    (show (1572864:ℝ)=6*262144 by norm_num).le.trans (mul_le_mul f a (by norm_num) (by positivity))
  rw [div_le_div_iff₀ (by linarith only [c,g]) (by linarith only [f])]
  linarith only [c,g]

theorem three_weights (b : 262144 ≤ p) (h : ¬3 ∣ p) (l : 6 ≤ d) (u : d*p ≤ v) :
    weight p v + weight p (v+p) + weight p (v+p+p) ≤
      (10001/10000) / d + (10001/10000) / ((d:ℝ)+1) := by
  have a := weight_le b l u
  have c := weight_le b (show 6 ≤ d+1 by omega)
    (show (d+1)*p ≤ v+p by rw [Nat.succ_mul]; omega)
  have e := weight_le b (show 6 ≤ d+1 by omega)
    (show (d+1)*p ≤ v+p+p by rw [Nat.succ_mul]; omega)
  have r := weight_le b l (show d*p ≤ v+p by omega)
  push_cast at c e
  by_cases f : 3 ∣ v
  · rw [weight,ite_eq_left f,zero_add]
    exact add_le_add r e
  by_cases g : 3 ∣ v+p
  · rw [show weight p (v+p)=0 by rw [weight,ite_eq_left g],add_zero]
    exact add_le_add a e
  have z : 3 ∣ v+p+p := by
    have u : v%3=1 ∨ v%3=2 := by omega
    have w : p%3=1 ∨ p%3=2 := by omega
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.add_mod v p]
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod] at g
    rcases u with u|u <;> rcases w with w|w <;> simp [u,w] at g ⊢
  rw [show weight p (v+p+p)=0 by rw [weight,ite_eq_left z],add_zero]
  exact add_le_add a c

theorem six_weights (b : 262144 ≤ p) (h : ¬3 ∣ p) (a : ℕ) :
    weight p (6*p+a) + weight p (7*p+a) + weight p (8*p+a) +
    (weight p (9*p+a) + weight p (10*p+a) + weight p (11*p+a)) ≤ 521/1000 := by
  have e := three_weights b h (show 6 ≤ 6 by decide) (Nat.le_add_right (6*p) a)
  have f := three_weights b h (show 6 ≤ 9 by decide) (Nat.le_add_right (9*p) a)
  rw [show 6*p+a+p=7*p+a by omega,show 7*p+a+p=8*p+a by omega] at e
  rw [show 9*p+a+p=10*p+a by omega,show 10*p+a+p=11*p+a by omega] at f
  apply (add_le_add e f).trans
  norm_num

end
end ResidueBounds
end ConjectureLab.Collatz
