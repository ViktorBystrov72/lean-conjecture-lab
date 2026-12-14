module

public import ConjectureLab.CollatzSavingLaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import ConjectureLab.CollatzHeads

/-!
# A time difference in an escaping component

A late state of a nonrepeating orbit can only have partners whose
entire future avoids any given finite set. The same holds after
removing any initial halvings from the partners.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Savings
open Finset

noncomputable section

open Partners Frontier

variable {n m t i j r k x y : ℕ}

/-- The forward paths eventually agree, with n starting t steps earlier. -/
def Ahead (n t x : ℕ) := ∃ r, orbit shortcut (t+r) n = orbit shortcut r x

theorem Ahead.tail (a : Ahead n t x) (j : ℕ) :
    Ahead n (t+j) (orbit shortcut j x) := by
  obtain ⟨r,e⟩ := a
  use r
  rw [show t+j+r=t+r+j by omega,shortcut_orbit_add,e,← shortcut_orbit_add,← shortcut_orbit_add,add_comm j]

theorem Ahead.unique (inj : InjectiveOrbit n) (a : Ahead n i x) (b : Ahead n j x) :
    i = j := by
  obtain ⟨r,e⟩ := a
  obtain ⟨s,f⟩ := b
  have h : orbit shortcut (i+r+s) n = orbit shortcut (j+s+r) n := by
    rw [shortcut_orbit_add,shortcut_orbit_add (j+s),e,f,
      ← shortcut_orbit_add,← shortcut_orbit_add,add_comm r]
  have := inj h
  omega

theorem Ahead.injective (a : Ahead n t x) (inj : InjectiveOrbit n) :
    InjectiveOrbit x := by
  intro i j e
  have b := a.tail i
  change orbit shortcut i x = orbit shortcut j x at e
  rw [e] at b
  exact Nat.add_left_cancel (b.unique inj (a.tail j))

theorem Same.ahead (pn : 0 < n) (c : Same (orbit shortcut t n) (2^k*x)) :
    Ahead n (t+k) x := by
  obtain ⟨r,a⟩ := c.together (shortcut_positive pn t)
  refine ⟨r,?_⟩
  have h := (a.advance k).1
  rw [add_comm r,shortcut_orbit_add k r (2^k*x),(halves k x).1] at h
  rw [add_assoc,shortcut_orbit_add,h]

/-- A threshold uniform over all choices of the partner and of the
time on its forward orbit. No lower bound on its starting size is needed. -/
theorem late_floor (inj : InjectiveOrbit n) (B : ℕ) :
    ∃ T : ℕ, ∀ t ≥ T, ∀ x, Ahead n t x → ∀ j, B ≤ orbit shortcut j x := by
  induction B with
  | zero => exact ⟨0,fun _ _ _ _ _ => Nat.zero_le _⟩
  | succ B ih =>
    obtain ⟨T,h⟩ := ih
    by_cases hit : ∃ i, Ahead n i B
    · obtain ⟨i,a⟩ := hit
      refine ⟨T+i+1,fun t ht x b j => ?_⟩
      have lo := h t (by omega) x b j
      have ne : orbit shortcut j x ≠ B := by
        intro e
        have c := b.tail j
        rw [e] at c
        have := a.unique inj c
        omega
      omega
    · refine ⟨T,fun t ht x b j => ?_⟩
      have lo := h t ht x b j
      have ne : orbit shortcut j x ≠ B := by
        intro e
        exact hit ⟨t+j,by rw [← e]; exact b.tail j⟩
      omega

end
end Savings
end ConjectureLab.Collatz
