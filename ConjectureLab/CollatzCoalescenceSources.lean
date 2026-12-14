module

public import ConjectureLab.CollatzCoalescenceAllTimes
import Mathlib.Tactic.NormNum

/-!
# Single linear equations for minimum-weight intervals
-/

@[expose] public section
namespace ConjectureLab.Collatz.Coalescence

open Partners

open Census Fusion

variable {L t p a k x y : ℕ}

theorem Valid.run (v : Valid L t p a) : Run t a L :=
  fun i w => ⟨(v.2 i (Nat.lt_succ_of_le w)).1,
    v.1.trans (v.2 i (Nat.lt_succ_of_le w)).2.symm⟩

theorem source2 :
    x ∈ windows 1 k 1 y ↔ 3 ≤ k ∧ 3*x+4 = 2^k*y := by
  have g : Valid 1 3 1 4 := by decide +kernel
  rw [singleton (s:=2) cut2 seeds2 g.run g.1 (by decide : 0 ≤ 1) (by decide +kernel),
    show orbit shortcut 3 4 = 2 by decide +kernel]
  norm_num
  omega

theorem source3 :
    x ∈ windows 2 k 2 y ↔ 5 ≤ k ∧ 9*x+28 = 2^k*y := by
  have g : Valid 2 5 2 4 := by decide +kernel
  rw [singleton (s:=4) cut3 seeds3 g.run g.1 (by decide : 0 ≤ 2) (by decide +kernel),
    show orbit shortcut 6 4 = 1 by decide +kernel]
  norm_num
  omega

theorem source5 :
    x ∈ windows 4 k 3 y ↔ 8 ≤ k ∧ 27*x+170 = 2^k*y := by
  have g : Valid 4 8 3 354 := by decide +kernel
  rw [singleton (s:=7) cut5 seeds5 g.run g.1 (by decide : 0 ≤ 4) (by decide +kernel),
    show orbit shortcut 9 354 = 19 by decide +kernel]
  norm_num
  omega

theorem source6 :
    x ∈ windows 5 k 4 y ↔ 11 ≤ k ∧ 81*x+1360 = 2^k*y := by
  have g : Valid 5 11 4 944 := by decide +kernel
  rw [singleton (s:=10) cut6 seeds6 g.run g.1 (by decide : 1 ≤ 5) (by decide +kernel),
    show orbit shortcut 12 944 = 19 by decide +kernel]
  norm_num
  omega

theorem source7 :
    x ∈ windows 6 k 5 y ↔ 13 ≤ k ∧ 243*x+5764 = 2^k*y := by
  have g : Valid 6 13 5 28564 := by decide +kernel
  rw [singleton (s:=12) cut7 seeds7 g.run g.1 (by decide : 2 ≤ 6) (by decide +kernel),
    show orbit shortcut 15 28564 = 212 by decide +kernel]
  norm_num
  omega

theorem source11 :
    x ∈ windows 10 k 6 y ↔ 16 ≤ k ∧ 729*x+42224 = 2^k*y := by
  have g : Valid 10 16 6 76176 := by decide +kernel
  rw [singleton (s:=15) cut11 seeds11 g.run g.1 (by decide : 1 ≤ 10) (by decide +kernel),
    show orbit shortcut 17 76176 = 424 by decide +kernel]
  norm_num
  omega

end ConjectureLab.Collatz.Coalescence
