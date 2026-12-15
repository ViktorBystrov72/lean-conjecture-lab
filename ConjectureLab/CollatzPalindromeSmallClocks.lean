module

public import ConjectureLab.CollatzPalindromeDecode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-arrival formulas for the two shortest palindromes
-/

@[expose] public section
namespace ConjectureLab.Collatz.Palindrome

open Filter Finset LeadTrit Real LogTwoThree

noncomputable section

variable {x y t d s i j k m n q : ℕ}

open Partners Delays

theorem forecast8 (p : 0 < x) (h : Minimal 8 (orbit shortcut s x)) :
    ∃ D, Arrival x D ∧ D + Nat.log 3 x + count s x = 2*s + 12 := by
  let z := orbit shortcut s x
  have f : ∃ d, Path 6 d z 4 ∧ 8+d+Nat.log 3 z = 12 := by
    rcases (eight_iff (shortcut_positive p s)).mp h with e|e|e
    · exact ⟨2,by unfold z Partners.Path; rw [e]; decide +kernel⟩
    · exact ⟨2,by unfold z Partners.Path; rw [e]; decide +kernel⟩
    exact ⟨1,by unfold z Partners.Path; rw [e]; decide +kernel⟩
  obtain ⟨d,w,r⟩ := f
  have a := from_four p ((show Path s (oddSteps s x) x z from ⟨rfl,rfl⟩).join w)
  have l := count_identity p s
  unfold z at r
  exact ⟨_,a.first.2,by omega⟩

/-- Here 1 may have been visited inside or before the word. -/
theorem forecast5 (p : 0 < x) (h : Minimal 5 (orbit shortcut s x))
    (a : x ≠ 1) (b : x ≠ 2) (c : x ≠ 4)
    (f : ∀ j < s, ¬Minimal 5 (orbit shortcut j x)) :
    ∃ D, Arrival x D ∧ D + Nat.log 3 x + count s x = 2*s + 4 := by
  have w : First x s := by
    refine ⟨(mark_iff (shortcut_positive p s)).mpr ((at5 (shortcut_positive p s)).mp h),?_⟩
    exact fun i g u => f i g ((at5 (shortcut_positive p i)).mpr
      ((mark_iff (shortcut_positive p i)).mp u))
  obtain ⟨d,r,e⟩ := clocks p a b c w
  exact ⟨_,r.first.2,by omega⟩

end
end ConjectureLab.Collatz.Palindrome
