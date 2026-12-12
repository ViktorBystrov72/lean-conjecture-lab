module

public import ConjectureLab.CollatzPositionCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Extra time for a prescribed ternary residue

Remove a short initial segment from an unrestricted path and replace
it by a path from the chosen class. This bounds the extra time
independently of the remaining number of odd inputs.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Positions
open Finset

noncomputable section

open Partners Frontier Savings

variable {a d t s j h : ℕ}

/-- Discard j odd inputs and ensure the new source is a unit.
At least j units of time can also be discarded. -/
theorem trim (h : CoverAll (j+d) t) (p : 0 < j) : Supply d (t-j) := by
  intro v u
  obtain ⟨y,q⟩ := h v u
  obtain ⟨k,r,l,e⟩ := oddSteps_suffix (show d ≤ oddSteps t y by rw [q.2]; omega)
  have f := oddSteps_add k r y
  rw [← l,q.2,e] at f
  have g : oddSteps k y = j := by omega
  have b := unit_target (g.symm ▸ p : 0 < oddSteps k y)
  have w : Path r d (orbit shortcut k y) v :=
    ⟨(shortcut_orbit_add _ _ _).symm.trans (l ▸ q.1),e⟩
  have le := oddSteps_le k y
  have z := w.pad (k-j)
  rw [show k-j+r=t-j by omega] at z
  exact ⟨_,scale_unit b _,z⟩

theorem Cover.splice (c : Cover a j s) (p : 0 < j) (l : j ≤ d) :
    Cover a d (s+(worst d-j)) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  exact c.join p (trim (worst_covers _) p)

theorem Cover.lower (c : Cover a d t) (hd : 0 < d) : worst d ≤ t :=
  worst_le.mpr ((zero_precision hd).mp (c.relax (Nat.zero_le _)))

theorem Cover.total (c : Cover a d t) (hd : 0 < d) : worst (a+d) ≤ a+t := by
  let b := 2^a-1
  have hb : b < 2^a := by unfold b; have := Nat.two_pow_pos a; omega
  have h : oddSteps a b = a := all_odd a
  have s := binary_iff (t := t) hd hb
  rw [h] at s
  apply worst_le.mpr
  intro v u
  obtain ⟨y,p,_⟩ := s.mp c v u
  exact ⟨y,p⟩

theorem exists_cover (a d : ℕ) (hd : 0 < d) :
    Cover a d (period a+(worst d-1)) :=
  ((one_iff a _).mpr le_rfl).splice (by decide) hd

open Classical in
/-- Least sufficient time, extended by zero when d is zero. -/
def clock (a d : ℕ) := Nat.find (show ∃ t, 0 < d → Cover a d t from
  ⟨_,exists_cover a d⟩)

theorem clock_covers (a : ℕ) (hd : 0 < d) : Cover a d (clock a d) := by
  classical
  exact Nat.find_spec (show ∃ t, 0 < d → Cover a d t from ⟨_,exists_cover a d⟩) hd

theorem clock_le (hd : 0 < d) : clock a d ≤ t ↔ Cover a d t := by
  classical
  refine ⟨(clock_covers a hd).later,fun e => ?_⟩
  exact Nat.find_min' (show ∃ t, 0 < d → Cover a d t from ⟨_,exists_cover a d⟩) (fun _ => e)

theorem clock_one (a : ℕ) : clock a 1 = period a := by
  have h (t : ℕ) := (clock_le (a := a) (t := t) (d := 1) (by decide)).trans (one_iff a t)
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

theorem clock_bounds (a : ℕ) (hd : 0 < d) :
    worst d ≤ clock a d ∧ worst (a+d) ≤ a+clock a d ∧
      clock a d+1 ≤ worst d+period a := by
  have q := clock_covers a hd
  have := (clock_le hd).mpr (exists_cover a d hd)
  have := (worst_bounds d).1
  exact ⟨q.lower hd,q.total hd,by omega⟩

/-- Two positions suffice to pay a bounded surcharge at every
greater depth. -/
theorem clock_two (l : a+2 ≤ 3*(h+1)) (hd : 2 ≤ d) :
    clock a d + 2 ≤ worst d + 19*(3^(h+1))^2 := by
  have b := (clock_le (by omega : 0 < d)).mpr
    ((two_cover h l le_rfl).splice (by decide) hd)
  have := (worst_bounds d).1
  omega

end
end Positions
end ConjectureLab.Collatz
