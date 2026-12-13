module

public import ConjectureLab.CollatzLeftCycle
public import ConjectureLab.CollatzMarkerOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Bounds from above on the critical rate

Rounding down at the left endpoint places the cycle rate strictly
above log base three of two. A lower bound on the cells controls
how far above that number the rate can lie.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CutPairs
open Finset

noncomputable section

open Choices Cuts

variable {A : ℕ → Prop} {X Z B Y F : ℕ → ℕ} {x y z w a b p q i j k H : ℕ}

variable {m c : ℕ}

theorem LowerCycle.basic (r : LowerCycle A Z B q) (i : ℕ) :
    2^i*Z i ≤ 3^levels B i*Z 0 := by
  induction i with
  | zero => simp [levels]
  | succ i ih =>
    calc
      _ = 2^i*(2*Z (i+1)) := by rw [pow_succ,mul_assoc]
      _ ≤ 2^i*(3^B i*Z i) := Nat.mul_le_mul_left _ (r.edge i).bounds.1
      _ = 3^B i*(2^i*Z i) := by ring
      _ ≤ 3^B i*(3^levels B i*Z 0) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [levels_next,pow_add]; ring

theorem LowerCycle.over (r : LowerCycle A Z B q) (h : Region A) :
    2^q < 3^levels B q := by
  have le := r.basic q
  rw [r.loop] at le
  exact lt_of_le_of_ne (Nat.le_of_mul_le_mul_right le (r.positive h 0))
    (Markers.powers_ne r.long _).symm

theorem LowerCycle.nonzero (r : LowerCycle A Z B q) (h : Region A) : 0 < levels B q := by
  by_contra! he
  have e := r.over h
  rw [Nat.eq_zero_of_le_zero he,pow_zero] at e
  exact not_lt_of_ge (Nat.two_pow_pos _) e

theorem Lower.loss (g : Lower A z b w) (hw : m ≤ w) :
    3^b*m*z ≤ (2*m+1)*w := by
  have := Nat.mul_le_mul_left m (show 3^b*z ≤ 2*w+1 by have := g.bounds; omega)
  nlinarith only [this,hw]

theorem LowerCycle.loss (r : LowerCycle A Z B q) (hi : ∀ j, m ≤ Z j) (i : ℕ) :
    3^levels B i*m^i*Z 0 ≤ (2*m+1)^i*Z i := by
  induction i with
  | zero => simp [levels]
  | succ i ih =>
    calc
      _ = (3^B i*m)*(3^levels B i*m^i*Z 0) := by rw [levels_next,pow_add,pow_succ]; ring
      _ ≤ (3^B i*m)*((2*m+1)^i*Z i) := Nat.mul_le_mul_left _ ih
      _ = (2*m+1)^i*(3^B i*m*Z i) := by ring
      _ ≤ (2*m+1)^i*((2*m+1)*Z (i+1)) := Nat.mul_le_mul_left _ ((r.edge i).loss (hi _))
      _ = _ := by rw [pow_succ,mul_assoc]

theorem LowerCycle.cap (r : LowerCycle A Z B q) (h : Region A) (hi : ∀ j, m ≤ Z j) :
    3^levels B q*m^q ≤ (2*m+1)^q := by
  have e := r.loss hi q
  rw [r.loop] at e
  exact Nat.le_of_mul_le_mul_right e (r.positive h 0)

theorem LowerCycle.below (r : LowerCycle A Z B q) (h : Region A)
    (hi : ∀ j, m ≤ Z j) (test : (2*m+1)^c < 3^a*m^c) : c*levels B q < a*q := by
  have le := Nat.pow_le_pow_left (r.cap h hi) c
  by_contra! bad
  apply not_lt_of_ge le
  calc
    _ = ((2*m+1)^c)^q := by rw [← pow_mul,← pow_mul,mul_comm q]
    _ < (3^a*m^c)^q := Nat.pow_lt_pow_left test r.long.ne'
    _ = 3^(a*q)*(m^c)^q := by rw [mul_pow,← pow_mul]
    _ ≤ 3^(c*levels B q)*(m^c)^q :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) bad)
    _ = _ := by rw [mul_pow (3^levels B q),← pow_mul,← pow_mul,← pow_mul,
                      mul_comm c,mul_comm q]

theorem LowerCycle.gap (r : LowerCycle (Live 48) Z B q) :
    201*levels B q < 127*q :=
  r.below (live_region (by decide) ⟨_,(r.inside 0).1⟩)
    (m := 512) (fun i => (r.inside i).1.jump) (by decide +kernel)

end
end CutPairs
end ConjectureLab.Collatz
