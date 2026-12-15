module

public import ConjectureLab.CollatzIncrementPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The sign of an inverse increment from the two shortcut clocks
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

theorem Pair.unit (p : Pair d t s x y z) (l : 0 < d) (u : ¬3 ∣ y) :
    2^s*(3*x) < 2^t*y := by
  have h := Nat.mul_lt_mul_of_pos_left ((back_bound y).2 u) (Nat.two_pow_pos t)
  linarith only [p.lower l,h]

theorem Pair.negative (p : Pair d t s x y z) (l : 0 < d)
    (e : 2^t*y < 2^s*(3*x)) : s+4 ≤ t := by
  by_contra! a
  have u : 3 ∣ y := by
    by_contra n
    exact (p.unit l n).not_gt e
  obtain ⟨k,b⟩ := Nat.exists_eq_add_of_le (show t ≤ s+3 by omega)
  have f := Nat.mul_lt_mul_of_pos_left e (Nat.two_pow_pos k)
  have g := Nat.mul_le_mul_left (2^k) (p.lower l)
  have c : 2^k*2^t = 2^s*8 := by rw [← pow_add,add_comm k,← b,pow_add]; rfl
  rw [← mul_assoc,c,mul_assoc,mul_left_comm (2^k)] at f
  rw [mul_left_comm (2^k),← mul_assoc (2^k) (2^t),c,mul_assoc (2^s) 8] at g
  have d₁ := Nat.lt_of_mul_lt_mul_left f
  have d₂ := Nat.le_of_mul_le_mul_left g (Nat.two_pow_pos s)
  rw [mul_left_comm] at d₁ d₂
  have := (back_bound y).1
  omega

theorem Pair.zero (p : Pair d t s x y z) (l : 0 < d) :
    2^t*y = 2^s*(3*x) ↔ t = s := by
  refine ⟨fun h => (odd_pow_unique p.shorter.odd (by have := p.longer.odd; omega) h).1,?_⟩
  rintro rfl
  apply congrArg (fun n => 2^t*n)
  have h := Nat.le_of_mul_le_mul_left p.upper (Nat.two_pow_pos t)
  have a : ¬y < 3*x := fun e => by
    have := p.negative l (Nat.mul_lt_mul_of_pos_left e (Nat.two_pow_pos _))
    omega
  have := p.shorter.odd
  have := p.longer.odd
  omega

theorem Pair.full (p : Pair d t s x y z) (e : s < t)
    (b : 2^s*(3*x) < 2^t*y) : t ≤ s+2 ∧ 2^t*y = 2^s*(3*x+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e.le
  have f := p.upper
  rw [pow_add,mul_assoc] at f b
  have u := Nat.le_of_mul_le_mul_left f (Nat.two_pow_pos s)
  have v := Nat.lt_of_mul_lt_mul_left b
  have q : 2^k*y = 3*x+1 := by omega
  refine ⟨?_,by rw [pow_add,mul_assoc,q]⟩
  by_contra! h
  have o := p.longer.odd
  have c : 8 ∣ grow x := by
    rw [grow_odd (by omega),← q]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (show 3 ≤ k by omega)) _
  by_cases a : 1 < x
  · exact short_first (d:=d) ⟨a,p.weak.1⟩ c
  rw [grow_odd (by omega)] at c
  omega

end
end ConjectureLab.Collatz.Increments
