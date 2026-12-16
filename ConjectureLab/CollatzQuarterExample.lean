module

public import ConjectureLab.CollatzQuarterLinks
public import ConjectureLab.CollatzDelayExamples

/-!
# A first-visit certificate with six small row offsets

The internal states after calibration are specified by their grid
coordinates and an offset of at most three. Neither a parity string nor
a table of visited integers is part of the statement.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Quarter.Example

open Partners

def start : ℕ := 11964567888947214024703
def afterRun : ℕ := 3^50 * ((start+1) / 2^50) - 1
def anchor : ℕ := 51535577998490764452488932005708917

/-- Ceiling of the lower row boundary, followed by a small offset. -/
def row (k d r : ℕ) : ℕ :=
  ((4*anchor+1)*3^d + 3*2^k - 1) / 2^(k+2) + r

theorem cells :
    Cell 14 anchor 122 73 (row 122 73 2) ∧
    Cell 14 anchor 244 142 (row 244 142 2) ∧
    Cell 14 anchor 366 213 (row 366 213 2) ∧
    Cell 14 anchor 488 286 (row 488 286 3) ∧
    Cell 14 anchor 610 340 (row 610 340 0) ∧
    Cell 14 anchor 732 393 (row 732 393 0) ∧
    row 732 393 0 = 74 := by decide +kernel

/-- The grid radius fails at an off-grid point. -/
theorem between :
    ∃ y, Path 84 56 anchor y ∧ ¬ Cell 14 anchor 84 56 y := by
  refine ⟨1394369195601505535870573451468111218,?_⟩
  unfold Partners.Path
  decide +kernel

set_option maxRecDepth 4096 in
theorem calibrated : Path 172 135 start anchor := by
  have run : Path 50 50 start afterRun := by unfold Partners.Path; decide +kernel
  have block : Path 122 85 afterRun anchor := by unfold Partners.Path; decide +kernel
  exact run.join block

set_option maxRecDepth 4096 in
theorem tail : Path 746 399 anchor 4 := by
  have h₁ : Path 122 73 anchor (row 122 73 2) := by unfold Partners.Path; decide +kernel
  have h₂ : Path 122 69 (row 122 73 2) (row 244 142 2) := by unfold Partners.Path; decide +kernel
  have h₃ : Path 122 71 (row 244 142 2) (row 366 213 2) := by unfold Partners.Path; decide +kernel
  have h₄ : Path 122 73 (row 366 213 2) (row 488 286 3) := by unfold Partners.Path; decide +kernel
  have h₅ : Path 122 54 (row 488 286 3) (row 610 340 0) := by unfold Partners.Path; decide +kernel
  have h₆ : Path 122 53 (row 610 340 0) (row 732 393 0) := by unfold Partners.Path; decide +kernel
  have h₇ : Path 14 6 (row 732 393 0) 4 := by unfold Partners.Path; decide +kernel
  have p := ((h₁.join h₂).join (h₃.join h₄)).join ((h₅.join h₆).join h₇)
  simp only [Nat.reduceAdd] at p
  exact p

theorem clock : Delays.Clock 11964567888947214024703 920 534 := by
  have p := calibrated.join tail
  simp only [Nat.reduceAdd,start] at p
  exact Delays.from_four (t := 918) (by decide) p

theorem arrival : Delays.Arrival 11964567888947214024703 1454 := clock.first.2

end ConjectureLab.Collatz.Quarter.Example
