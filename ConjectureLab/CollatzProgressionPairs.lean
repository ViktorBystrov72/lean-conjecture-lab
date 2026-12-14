module

public import ConjectureLab.CollatzProgressionPatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Two-position adjustments that respect an auxiliary modulus

A return modulo m times a power of three lets us use the
quadratic lift with the same residue modulo m. Throughout the
construction m is prime to three.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Progressions
open Finset

noncomputable section

open Positions Frontier Partners Savings

variable {m E P p a x y i j b v z c h : ℕ}

open Patches

theorem coprime_three (u : ¬3 ∣ m) (a : ℕ) : m.Coprime (3^a) :=
  (Nat.prime_three.coprime_iff_not_dvd.mpr u).symm.pow_right _

theorem Turn.more (q : Turn (m*3^E) p) (l : E ≤ a) :
    Turn (m*3^a) (p*3^(a-E)) := by
  have h := q.lift (a-E)
  rw [mul_assoc,← pow_add,Nat.add_sub_of_le l] at h
  exact h

theorem multiply_unit (u : ¬3 ∣ m) (w : ¬3 ∣ c) : ¬3 ∣ m*c :=
  mt Nat.prime_three.dvd_mul.mp (not_or.mpr ⟨u,w⟩)

theorem Turn.pair (q : Turn (m*3^a) P)
    (eq : 2^P=1+m*3^a*c) (l : x ≤ y) (r : y ≤ 18*3^h) :
    Pattern (20*P*3^h) 2 (value (3^a) (m*c) x y) ∧
      value (3^a) (m*c) x y ≡ 5 [MOD m] := by
  have e : 2^P=1+3^a*(m*c) := by rw [eq]; ring
  unfold Patches.value
  rw [← e,← pow_mul,← pow_mul]
  constructor
  · rw [mul_comm 2,← pow_succ]
    apply Pattern.two (by have := Nat.mul_le_mul_left P l; omega)
    have t := Nat.mul_le_mul_left P r
    have p := q.step
    have f : 0 < P*3^h := by positivity
    linarith only [t,f]
  · have f := (q.repeats x).of_dvd (dvd_mul_right m (3^a))
    have g := (q.repeats y).of_dvd (dvd_mul_right m (3^a))
    exact (f.mul_left 3).add (g.mul_left 2)

theorem Turn.upper (q : Turn (m*3^a) P)
    (u : ¬3 ∣ m) (l : h+2 ≤ a) :
    Sweep (m*3^(2*a+2)) (m*3^(2*a+2)*3^h) 2 (20*P*3^h) := by
  obtain ⟨c,f,e⟩ := q.next
  refine ⟨value (3^a) (m*c) 1 (18*3^h),fun v g => ?_⟩
  obtain ⟨i,_,r⟩ := Positions.shift g h
  obtain ⟨x,y,t,b,w⟩ := high_block l (multiply_unit u f) (m*i)
  obtain ⟨p,k⟩ := q.pair e t b
  have a0 := (q.pair (x := 1) (h := h) e (show 0 < 18*3^h by positivity) le_rfl).2
  refine ⟨_,p,?_⟩
  apply Nat.ModEq.trans _ r
  rw [mul_assoc m,← pow_add]
  apply (Nat.modEq_and_modEq_iff_modEq_mul (coprime_three u _)).mp
  constructor
  · apply (k.trans a0.symm).trans
    rw [mul_assoc m]
    exact (Nat.add_mul_mod_self_left _ _ _).symm
  · convert w using 1
    ring

theorem Turn.shifted_pair (q : Turn (m*3^E) p) (l : E ≤ a)
    (g : 2^(p*i)*5 ≡ v [MOD m*3^a])
    (t : i < 3^(a-E)) (r : x ≤ y) (b : y < 27*3^a) :
    Pattern (28*(p*3^(a-E))*3^a) 2
      (2^(p*i)*(3*(2^(p*3^(a-E)))^x+2*(2^(p*3^(a-E)))^y)) ∧
    2^(p*i)*(3*(2^(p*3^(a-E)))^x+2*(2^(p*3^(a-E)))^y) ≡ v [MOD m] := by
  let P := p*3^(a-E)
  have np : 0 < P := Nat.mul_pos q.step (by positivity)
  have t' := Nat.mul_lt_mul_of_pos_left t q.step
  change p*i < P at t'
  have b' := Nat.mul_le_mul_left P (show y+1 ≤ 27*3^a from b)
  have k : p*i+P*y+1 < 28*P*3^a := by
    have f := Nat.le_mul_of_pos_right P (show 0 < (3:ℕ)^a by positivity)
    linarith only [t',b',f,np]
  constructor
  · have z : p*i+P*x < p*i+P*y+1 := by have := Nat.mul_le_mul_left P r; omega
    convert Pattern.two z k using 1
    unfold P
    rw [pow_succ 2,pow_add,pow_add,← pow_mul,← pow_mul]
    ring
  · have z := ((q.more l).returns.of_dvd (dvd_mul_right m (3^a)))
    have h := ((z.pow x).mul_left 3).add ((z.pow y).mul_left 2)
    rw [one_pow,one_pow] at h
    exact (h.mul_left _).trans (g.of_dvd (dvd_mul_right m (3^a)))

end
end Progressions
end ConjectureLab.Collatz
