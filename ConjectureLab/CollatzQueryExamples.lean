module

public import ConjectureLab.CollatzQueryDeadline

/-!
# Concrete endpoint and first-visit checks
-/

@[expose] public section
namespace ConjectureLab.Collatz.Blocks

open Delays

theorem nine_blocks : sample 27 8 = 8 ∧ sample 27 9 = 1 ∧
    checks 41 = 14 ∧ elapsed 27 9 = 70 ∧ odds 27 9 = 41 := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem twenty_blocks : sample 1723519 19 = 2 ∧ sample 1723519 20 = 1 ∧
    checks 207 = 50 ∧ elapsed 1723519 20 = 349 ∧ odds 1723519 20 = 207 := by
  decide +kernel

theorem arrival_example : Arrival 1723519 556 := by
  obtain ⟨_,e,_,t,d⟩ := twenty_blocks
  have h := depth (by decide : 0 < 1723519) e
  rwa [t,d] at h

end ConjectureLab.Collatz.Blocks
