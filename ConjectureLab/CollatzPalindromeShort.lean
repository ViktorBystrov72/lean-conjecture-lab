module

public import ConjectureLab.CollatzPalindromeCertificates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# All obstruction lengths below 65 and the two shortest words
-/

@[expose] public section
namespace ConjectureLab.Collatz.Palindrome

open Filter Finset LeadTrit Real LogTwoThree

noncomputable section

variable {x y t d s i j k m n q : ℕ}

theorem Minimal.five_le (h : Minimal q x) (p : 0 < x) : 5 ≤ q := by
  by_contra! l
  exact h.narrow p (broad_short p (.inl (by omega)))

set_option maxRecDepth 8192 in
theorem short_records :
    checkAll (fun r => !newLow r || decide (r < 5 ∨ r=5 ∨ r=8 ∨ r=27 ∨ r=46)) 65 = true := by
  decide +kernel

theorem Minimal.below65 (h : Minimal q x) (p : 0 < x) (l : q < 65) :
    q=5 ∨ q=8 ∨ q=27 ∨ q=46 := by
  have w := all_true short_records l
  simp only [newLow_iff.mpr h.record,Bool.not_true,Bool.false_or,decide_eq_true_eq] at w
  exact w.resolve_left (h.five_le p).not_gt

theorem at5 (p : 0 < x) : Minimal 5 x ↔ x=2 ∨ x=8 := by
  refine ⟨fun h => (test_iff p).mp ?_,?_⟩
  · by_contra v
    exact h.narrow p ((broad_five p).mpr v)
  rintro (rfl|rfl) <;> apply recognize.mp <;> decide +kernel

set_option maxRecDepth 8192 in
theorem sources8 :
    checkAll (fun z => !matchesCounts 8 z || decide (z=24 ∨ z=26 ∨ z=80)) 128 = true := by
  decide +kernel

theorem eight_iff (p : 0 < x) : Minimal 8 x ↔ x=24 ∨ x=26 ∨ x=80 := by
  constructor
  · intro h
    have l : x < 128 := small_source (h.narrow p)
    have w := all_true sources8 l
    simpa only [counts_iff.mpr (minimal_iff.mp h).2,Bool.not_true,Bool.false_or,
      decide_eq_true_eq] using w
  rintro (rfl|rfl|rfl) <;> apply recognize.mp <;> decide +kernel

theorem exit27 (p : 0 < x) (h : Minimal 27 x) : orbit shortcut 27 x = 10 := by
  obtain ⟨_,_,b⟩ := h.bottom
  exact (at27 p h b).2.2

theorem exit46 (p : 0 < x) (h : Minimal 46 x) :
    orbit shortcut 46 x = 10 ∨ orbit shortcut 46 x = 244 ∨ orbit shortcut 46 x = 251 := by
  obtain ⟨_,_,b⟩ := h.bottom
  rcases at46 p h b with ⟨_,_,v⟩|⟨_,v⟩|⟨_,v⟩ <;> omega

end
end ConjectureLab.Collatz.Palindrome
