module

public import ConjectureLab.CollatzProgressionLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A mixed ternary and coprime modulus at logarithmic odd depth

Write the desired modulus as m times a power of three. The
ordered digits cover the part from m and the beginning of
the ternary expansion. Four earlier positions cover the rest,
at a cost proportional to m times 3^(4h) for 7h digits.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Progressions
open Finset

noncomputable section

open Positions Frontier Partners Savings

variable {m p j d h E a t x : ℕ}

def length (m h j : ℕ) := 4576*m*3^(4*h)+8*m*(2*j+1)

theorem delay (g : Pattern t d x) (n : ℕ) :
    Pattern (n+t) d (2^n*x) := by
  simpa only [mul_zero,zero_add] using Patches.append (Pattern.nil n) g

theorem four_pattern : Pattern 4 4 65 := by
  have g := (Pattern.two (show 0 < 1 by decide) (show 1 < 2 by decide)).snoc
    (show 2 < 3 by decide)
  exact g.snoc (show 3 < 4 by decide)

/-- If the return already preserves many digits, a common
translation of all four positions suffices. -/
theorem Turn.many (q : Turn (m*3^E) p) (l : 3*h < E) :
    Sweep (m*3^E) (m*3^E*3^(7*h+4-E)) 4 (2288*p*3^(4*h)) := by
  refine ⟨65,fun v r => ?_⟩
  obtain ⟨i,b,f⟩ := q.walk (by decide : ¬3 ∣ 65) r (7*h+4-E)
  refine ⟨_,(delay four_pattern (p*i)).later ?_,f⟩
  have s := b.trans_le (Nat.pow_le_pow_right (by decide : 0<3)
    (show 7*h+4-E ≤ 4*h+4 by omega))
  have w := Nat.mul_lt_mul_of_pos_left s q.step
  rw [pow_add 3 (4*h)] at w
  have np := q.step
  have k : 0 < p*3^(4*h) := by positivity
  linarith only [w,k]

theorem Turn.patch (q : Turn (m*3^E) p) (odd : ¬2 ∣ m) (u : ¬3 ∣ m)
    (ph : 0<h) : Sweep (m*3^E) (m*3^E*3^(7*h+4-E)) 4 (2288*p*3^(4*h)) := by
  by_cases l : E ≤ 3*h
  · rw [mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : E ≤ 7*h+4)]
    exact q.four u odd l ph
  exact q.many (by omega)

theorem precision (odd : ¬2 ∣ m) (u : ¬3 ∣ m) (size : m ≤ 3^j)
    (ph : 0<h) (l : a ≤ 7*h) :
    Spans (m*3^a) (2*j+5) (length m h j) := by
  obtain ⟨p,E,lp,hi,q⟩ := stride odd
  have np : 0<m := by omega
  have z : m*3^E ≤ 3^(2*j+1) := by
    rw [pow_succ',mul_comm 2 j,pow_mul,pow_two]
    have g := Nat.mul_le_mul_left m hi
    rw [show m*(3*m)=3*(m*m) by ring] at g
    exact g.trans (Nat.mul_le_mul_left 3 (Nat.mul_le_mul size size))
  have d : m*3^a*3^4 ∣ m*3^E*3^(7*h+4-E) := by
    rw [mul_assoc m,mul_assoc m,← pow_add,← pow_add]
    exact mul_dvd_mul_left _ (Nat.pow_dvd_pow _ (by omega))
  have f := (q.patch odd u ph).attach (q.spans (by positivity) z)
    (odd_prod odd _) (by omega) rfl d
  rw [show 4+(2*j+1)=2*j+5 by omega] at f
  exact f.later (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
    (Nat.mul_le_mul_right _ (by omega)))

theorem mixed (odd : ¬2 ∣ m) (u : ¬3 ∣ m) (size : m ≤ 3^j)
    (ph : 0<h) (l : a ≤ 7*h) :
    Routes (m*3^a) (2*j+5) (length m h j) := by
  have np : 0<m := by omega
  exact (precision odd u size ph l).routes (by positivity) (by omega)

end
end Progressions
end ConjectureLab.Collatz
