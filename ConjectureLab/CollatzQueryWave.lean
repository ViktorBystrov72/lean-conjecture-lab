module

public import ConjectureLab.CollatzQueryExamples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The change in a residue test on reading one more ternary digit

The difference is integral, with values 2, -1 and 0. Its sum on three
lifts of any fixed residue vanishes.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

variable {a b n x y v w : ℕ}

def indicator (n a x : ℕ) : ℤ := if x%3^n = a%3^n then 1 else 0

def wave (n a x : ℕ) : ℤ := 3*indicator (n+1) a x - indicator n a x

theorem wave_congr (h : x ≡ y [MOD 3^(n+1)]) (a : ℕ) : wave n a x = wave n a y := by
  have l : x%3^n = y%3^n := h.of_dvd (pow_dvd_pow 3 (Nat.le_succ n))
  have z : x%3^(n+1) = y%3^(n+1) := h
  simp only [wave,indicator,l,z]

theorem indicator_next (n a x : ℕ) :
    indicator (n+1) a x =
      if (x/3^n)%3 = (a/3^n)%3 then indicator n a x else 0 := by
  have h : x%3^(n+1) = a%3^(n+1) ↔
      x%3^n = a%3^n ∧ x/3^n%3 = a/3^n%3 := by
    rw [pow_succ]
    constructor
    · intro e
      have g := congrArg (· / 3^n) e
      have l := congrArg (· % 3^n) e
      rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self] at g
      rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_mod] at l
      exact ⟨l,g⟩
    rintro ⟨u,v⟩
    rw [Nat.mod_mul,Nat.mod_mul,u,v]
  unfold indicator
  simp only [h]
  split_ifs <;> first | rfl | tauto

theorem digits_three (u : ¬3 ∣ v) (z : w%3 = (2*v)%3) (x y : ℕ) (b : ℤ) :
    (if x%3=y%3 then b else 0) +
    (if (v+x)%3=y%3 then b else 0) +
    (if (w+x)%3=y%3 then b else 0) = b := by
  rw [Nat.add_mod v x,Nat.add_mod w x,z,Nat.mul_mod 2 v]
  have r : v%3=1 ∨ v%3=2 := by omega
  have l : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  rcases r with h|h <;> rcases l with g|g|g <;> rw [h,g] <;> norm_num <;>
    split_ifs <;> omega

theorem wave_zero (u : ¬3 ∣ v) (z : w%3 = (2*v)%3) (n a x : ℕ) :
    wave n a x + wave n a (3^n*v+x) + wave n a (3^n*w+x) = 0 := by
  have h (v : ℕ) : indicator n a (3^n*v+x) = indicator n a x := by
    simp only [indicator,Nat.mul_add_mod]
  simp only [wave,indicator_next,h,Nat.mul_add_div (by positivity : 0 < 3^n)]
  linarith only [digits_three u z (x/3^n) (a/3^n) (indicator n a x)]

end ConjectureLab.Collatz.Census
