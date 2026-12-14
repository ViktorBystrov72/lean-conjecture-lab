module

public import ConjectureLab.CollatzSeparationFree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Extending a finite lap periodically

The lift repeats exactly the first p vertices and preserves the
rise count. Disjointness of their ternary cylinders excludes every
proper ternary prefix relation in the periodic extension.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Separation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers

variable {X : ℕ → ℕ} {p u i j : ℕ}

def roll (X : ℕ → ℕ) (p i : ℕ) : ℕ := X (i%p)

theorem roll_initial (a : Lap X p u) (le : i ≤ p) : roll X p i = X i := by
  rcases lt_or_eq_of_le le with lt|rfl
  · unfold roll; rw [Nat.mod_eq_of_lt lt]
  · unfold roll; rw [Nat.mod_self,a.loop]

theorem roll_circuit (a : Lap X p u) (pos : 0 < p) : Circuit (roll X p) p where
  long := pos
  edge i := by
    have hi := Nat.mod_lt i pos
    have next : roll X p (i+1) = roll X p (i%p+1) := by
      unfold roll
      rw [Nat.mod_add_mod]
    rw [next,roll_initial a hi]
    exact a.edge _ hi
  period i := by simp [roll]

theorem roll_weight (a : Lap X p u) : weight (roll X p) p = u := by
  rw [← a.total,weight,weight]
  apply sum_congr rfl
  intro i hi
  have lt := mem_range.mp hi
  rw [roll_initial a lt.le,roll_initial a lt]

theorem Free.simple (f : Free X p) : Simple X p := by
  intro i j lt hi
  simpa using f i j (lt.trans hi) hi lt.ne 0

theorem Free.no_third (f : Free X p) (h : 0 < p) (pos : ∀ i < p, 0 < X i)
    (i j b : ℕ) (pb : 0 < b) : roll X p i / 3^b ≠ roll X p j := by
  unfold roll
  have li := Nat.mod_lt i h
  have lj := Nat.mod_lt j h
  by_cases e : i%p=j%p
  · rw [e]
    exact (Nat.div_lt_self (pos _ lj) (one_lt_pow₀ (by decide) pb.ne')).ne
  exact f _ _ li lj e b

theorem Free.primitive (f : Free X p) (a : Lap X p u) (q : ℕ) (pos : 0 < q) (lt : q < p) :
    roll X p q ≠ roll X p 0 := by
  rw [roll_initial a lt.le,roll_initial a (Nat.zero_le _)]
  exact (f.simple 0 q pos lt).symm

end
end Separation
end ConjectureLab.Collatz
