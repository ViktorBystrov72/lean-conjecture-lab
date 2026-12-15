module

public import ConjectureLab.CollatzPalindromeShort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reading the ordinary first-arrival time at an arbitrary position
-/

@[expose] public section
namespace ConjectureLab.Collatz.Palindrome

open Filter Finset LeadTrit Real LogTwoThree

noncomputable section

variable {x y t d s i j k m n q : ℕ}

open Partners Delays

/-- The first visit is certified by a path to 4. Such a path cannot contain 1. -/
theorem forecast (p : 0 < x) (h : Minimal q (orbit shortcut s x))
    (w : Path t d (orbit shortcut (s+q) x) 4) :
    ∃ D, Arrival x D ∧
      D + Nat.log 3 x + count s x =
        2*s + q + (rank q-1) + Nat.log 3 (orbit shortcut (s+q) x) + t + 2 + d := by
  have a := count_identity p (s+q)
  have e := ones_add s q x
  have b := ones_sum (s+q) x
  have c := ones_sum s x
  have g := h.total
  have k := from_four p ((show Path (s+q) (oddSteps (s+q) x) x
    (orbit shortcut (s+q) x) from ⟨rfl,rfl⟩).join w)
  exact ⟨_,k.first.2,by omega⟩

theorem forecast27 (p : 0 < x) (h : Minimal 27 (orbit shortcut s x)) :
    ∃ D, Arrival x D ∧ D + Nat.log 3 x + count s x = 2*s + 51 := by
  have e : orbit shortcut (s+27) x = 10 := by
    rw [shortcut_orbit_add,exit27 (shortcut_positive p s) h]
  obtain ⟨D,w,a⟩ := forecast p h (t:=3) (d:=1) (by rw [e]; unfold Partners.Path; decide +kernel)
  rw [e,show rank 27 = 17 by decide +kernel,show Nat.log 3 10 = 2 by decide +kernel] at a
  exact ⟨D,w,by omega⟩

def read46 (y : ℕ) :=
  if bit (orbit shortcut 4 y) = 1 then 82
  else if bit (orbit shortcut 15 y) = 1 then 100 else 144

theorem forecast46 (p : 0 < x) (h : Minimal 46 (orbit shortcut s x)) :
    ∃ D, Arrival x D ∧ D + Nat.log 3 x + count s x =
      2*s + read46 (orbit shortcut (s+46) x) := by
  have g := exit46 (shortcut_positive p s) h
  rw [← shortcut_orbit_add] at g
  have r : rank 46 = 29 := by decide +kernel
  rcases g with e|e|e
  · obtain ⟨D,w,a⟩ := forecast p h (t:=3) (d:=1) (by rw [e]; unfold Partners.Path; decide +kernel)
    rw [e,r,show Nat.log 3 10 = 2 by decide +kernel] at a
    rw [e,show read46 10 = 82 by decide +kernel]
    exact ⟨D,w,by omega⟩
  · obtain ⟨D,w,a⟩ := forecast p h (t:=14) (d:=5) (by rw [e]; unfold Partners.Path; decide +kernel)
    rw [e,r,show Nat.log 3 244 = 5 by decide +kernel] at a
    rw [e,show read46 244 = 100 by decide +kernel]
    exact ⟨D,w,by omega⟩
  obtain ⟨D,w,a⟩ := forecast p h (t:=41) (d:=22) (by rw [e]; unfold Partners.Path; decide +kernel)
  rw [e,r,show Nat.log 3 251 = 5 by decide +kernel] at a
  rw [e,show read46 251 = 144 by decide +kernel]
  exact ⟨D,w,by omega⟩

end
end ConjectureLab.Collatz.Palindrome
