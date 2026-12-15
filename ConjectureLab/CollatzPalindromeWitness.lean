module

public import ConjectureLab.CollatzPalindromeSmallClocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Examples for all three exits and a pair indistinguishable for 62 readings
-/

@[expose] public section
namespace ConjectureLab.Collatz.Palindrome

open Filter Finset LeadTrit Real LogTwoThree

noncomputable section

variable {x y t d s i j k m n q : ℕ}

open Delays

set_option maxRecDepth 8192 in
theorem example27 : Minimal 27 721 ∧ orbit shortcut 27 721 = 10 := by
  rw [← recognize]
  decide +kernel

set_option maxRecDepth 8192 in
theorem examples46 :
    (Minimal 46 2169 ∧ orbit shortcut 46 2169 = 10) ∧
    (Minimal 46 728 ∧ orbit shortcut 46 728 = 244) ∧
    (Minimal 46 2183 ∧ orbit shortcut 46 2183 = 251) := by
  simp only [← recognize]
  decide +kernel

set_option maxRecDepth 8192 in
theorem neighbors :
    Nat.log 3 1455 = Nat.log 3 1456 ∧ Same 61 1455 1456 ∧
    bit (orbit shortcut 62 1455) ≠ bit (orbit shortcut 62 1456) ∧
    Minimal 46 (orbit shortcut 1 1455) ∧ Minimal 46 (orbit shortcut 1 1456) ∧
    Arrival 1455 140 ∧ Arrival 1456 96 := by
  have c : Clock 1455 90 50 :=
    from_four (t:=88) (by decide) (by unfold Partners.Path; decide +kernel)
  have d : Clock 1456 63 33 :=
    from_four (t:=61) (by decide) (by unfold Partners.Path; decide +kernel)
  refine ⟨by decide +kernel,?_,by decide +kernel,examples46.2.2.1,examples46.2.1.1,
    c.first.2,d.first.2⟩
  have w : checkAll (fun i => decide (bit (orbit shortcut i 1455) =
      bit (orbit shortcut i 1456))) 62 = true := by decide +kernel
  exact fun i l => of_decide_eq_true (all_true w (show i < 62 by omega))

end
end ConjectureLab.Collatz.Palindrome
