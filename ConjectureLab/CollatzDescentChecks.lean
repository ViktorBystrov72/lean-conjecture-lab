module

public import ConjectureLab.CollatzDescentRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Checking the integer inequality without expanding the distant blocks

Only blocks with indices below k use actual starting values.
At k = 5 and time 7 the block containing 27 is still nonempty.
The test with N = 12 already certifies all starts below 16.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M : ℕ} {S : Finset ℕ}

def fastUnits (k n t : ℕ) : ℕ :=
  (∑ j ∈ range n,
    (if j < k then (survivors t j).card else pathCount j) * 4^(3*n-j)) + 2*31^n

theorem fastUnits_eq (k n t : ℕ) : fastUnits k n t = units k n t := by
  simp only [fastUnits,units,population,pathCount_card]

theorem fast_certificate (h : fastUnits k n t * 4^b < 64^n)
    (p : 0 < x) (l : x < 2^(b+1)) : ReachesOne step x := by
  rw [fastUnits_eq] at h
  exact integer_certificate h p l

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem paths_twenty : pathCount 20 = 27328 := by decide +kernel

theorem waiting_27 : 11 ∈ survivors 7 4 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem example_score : fastUnits 5 12 7 = 72371911709841296642 := by decide +kernel

theorem through_fifteen (p : 0 < x) (l : x < 16) : ReachesOne step x :=
  fast_certificate (k := 5) (n := 12) (t := 7) (b := 3) (by rw [example_score]; decide) p l

end
end Descent
end ConjectureLab.Collatz
