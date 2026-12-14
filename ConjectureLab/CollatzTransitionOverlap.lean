module

public import ConjectureLab.CollatzTransitionGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Overlap inequalities for ternary cylinders

Both inequalities are strict. The right endpoint coordinate
gives one side with no slack. The ordinary coordinate gives the
other side with an explicit error depending on the minimum.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Transitions
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally

variable {Y : ℕ → ℕ} {i j : Slot} {a b t M : ℕ}

def Candidate (M : ℕ) (i j : Slot) (t : ℕ) : Prop :=
  phase i+27*shift i j t=17*t+1+phase j ∧
  3^shift i j t * word i < 2^t*(word j+1) ∧
  (2*(3*M))^t * word j < 3^shift i j t*(3*M+1)^t*(word i+1)

instance (M : ℕ) (i j : Slot) (t : ℕ) : Decidable (Candidate M i j t) := by
  unfold Candidate
  infer_instance

theorem Hop.left (h : Hop M Y t i j a b) (le : 297 ≤ M) :
    3^shift i j t * word i < 2^t*(word j+1) := by
  have cmp : 3^weight Y t*(Y 0+1) ≤ 2^t*(Y t+1) := by simpa using h.passage.scale_le
  apply Nat.lt_of_mul_lt_mul_left (a := 3^b)
  calc
    _ = 3^weight Y t*(3^a*word i) := by
      rw [← mul_assoc,← pow_add,← (h.difference le).1,pow_add,mul_assoc]
    _ < 3^weight Y t*(Y 0+1) := Nat.mul_lt_mul_of_pos_left
      (Nat.lt_succ_of_le h.first.range.1) (by positivity)
    _ ≤ 2^t*(Y t+1) := cmp
    _ ≤ 2^t*(3^b*(word j+1)) := Nat.mul_le_mul_left _ h.last.range.2
    _ = _ := by ring

theorem Hop.right (h : Hop M Y t i j a b) (le : 297 ≤ M) :
    (2*(3*M))^t * word j < 3^shift i j t*(3*M+1)^t*(word i+1) := by
  have cmp : (2*(3*M))^t*Y t ≤ 3^weight Y t*(3*M+1)^t*Y 0 := by
    simpa using h.passage.upper (m := M) (fun _ f => f)
  apply Nat.lt_of_mul_lt_mul_left (a := 3^b)
  calc
    _ = (2*(3*M))^t * (3^b*word j) := by ring
    _ ≤ (2*(3*M))^t * Y t := Nat.mul_le_mul_left _ h.last.range.1
    _ ≤ 3^weight Y t*(3*M+1)^t*Y 0 := cmp
    _ < 3^weight Y t*(3*M+1)^t*(3^a*(word i+1)) :=
      Nat.mul_lt_mul_of_pos_left h.first.range.2 (by positivity)
    _ = 3^(weight Y t+a)*(3*M+1)^t*(word i+1) := by rw [pow_add]; ring
    _ = _ := by rw [(h.difference le).1,pow_add]; ring

theorem Hop.candidate (h : Hop M Y t i j a b) (le : 297 ≤ M) : Candidate M i j t :=
  ⟨(h.difference le).2,h.left le,h.right le⟩

end
end Transitions
end ConjectureLab.Collatz
