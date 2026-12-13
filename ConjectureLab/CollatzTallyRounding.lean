module

public import ConjectureLab.CollatzSeparationExamples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A ternary prefix in one step of the integer potential

For either binary edge, the right endpoint of its output is the
right endpoint of its input rounded up to an even integer, times
the leading multiplier. The resulting shift in the ternary scale
is exactly a leading digit test.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Tally
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation

variable {x y z w a : ℕ}

def top (x : ℕ) := 2*(x/2+1)

theorem bounds (x : ℕ) : x+1 ≤ top x ∧ top x ≤ x+2 := by unfold top; omega

theorem top_edge (h : Allowed x y) : 2*(y+1) = 3^rise x y * top x := by
  unfold rise top
  split
  · rw [pow_zero,one_mul]; omega
  · rcases h with e|⟨o,e⟩
    · contradiction
    rw [pow_one]
    omega

theorem top_le : top z ≤ 3^a * top x ↔ z+1 ≤ 3^a * top x := by
  unfold top
  rw [Nat.mul_left_comm (3^a)]
  omega

/-- Code of one even reference input. The whole number is an allowed prefix. -/
def Code (x z : ℕ) := x%2 = 0 ∧ ∃ a, z/3^a = x+1

theorem code_iff : Code x z ↔
    ∃ a : ℕ, 3^a * (x+1) < z+1 ∧ z+1 ≤ 3^a * top x := by
  constructor
  · rintro ⟨even,a,e⟩
    have lo := (Nat.le_div_iff_mul_le (show 0 < 3^a by positivity)).mp e.ge
    have hi := (Nat.div_lt_iff_lt_mul (show 0 < 3^a by positivity)).mp
      (show z/3^a < x+1+1 by omega)
    rw [Nat.mul_comm] at lo hi
    exact ⟨a,by omega,by rw [show top x = x+1+1 by unfold top; omega]; omega⟩
  · rintro ⟨a,lo,hi⟩
    have lt : x+1 < top x := Nat.lt_of_mul_lt_mul_left (lo.trans_le hi)
    have even : x%2 = 0 := by unfold top at lt; omega
    refine ⟨even,a,?_⟩
    rw [show top x = x+1+1 by unfold top; omega,Nat.mul_comm] at hi
    rw [Nat.mul_comm] at lo
    have l := (Nat.le_div_iff_mul_le (show 0 < 3^a by positivity)).mpr (Nat.le_of_lt_succ lo)
    have t := (Nat.div_lt_iff_lt_mul (show 0 < 3^a by positivity)).mpr hi
    omega

open scoped Classical in
def bit (x z : ℕ) : ℕ := if Code x z then 1 else 0

theorem bit_one : bit x z = 1 ↔ Code x z := by
  classical
  simp [bit]

theorem bit_zero : bit x z = 0 ↔ ¬ Code x z := by
  classical
  simp [bit]

theorem drop_exact {m n : ℕ}
    (old : ∀ a : ℕ, m ≤ a ↔ z+1 ≤ 3^a*(x+1))
    (new : ∀ a : ℕ, n ≤ a ↔ z+1 ≤ 3^a*top x) :
    n + bit x z = m := by
  have le : n ≤ m := (new m).mpr (((old m).mp le_rfl).trans
    (Nat.mul_le_mul_left _ (bounds x).1))
  have one : m ≤ n+1 := by
    apply (old _).mpr
    rw [pow_succ,Nat.mul_assoc]
    exact ((new n).mp le_rfl).trans (Nat.mul_le_mul_left _ (by have := bounds x; omega))
  by_cases eq : n=m
  · have none : ¬ Code x z := by
      intro yes
      obtain ⟨a,lt,hi⟩ := code_iff.mp yes
      exact not_lt_of_ge ((old a).mp (eq ▸ (new a).mpr hi)) lt
    rw [bit_zero.mpr none]
    omega
  · have some : Code x z := code_iff.mpr
      ⟨n,lt_of_not_ge (fun bad => eq (le_antisymm le ((old n).mpr bad))),(new n).mp le_rfl⟩
    rw [bit_one.mpr some]
    omega

end
end Tally
end ConjectureLab.Collatz
