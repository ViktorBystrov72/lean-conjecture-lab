module

public import ConjectureLab.CollatzSpectrumEscape
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A first synchronized meeting after one orbit has entered a cycle
-/

@[expose] public section
namespace ConjectureLab.Collatz.Spectrum

open Finset Filter Partners Frontier Savings
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


open Periods

theorem retreat (e : Meet t x w) (h : i ≤ t) (u : orbit shortcut i x ∈ periodicPoints)
    (v : orbit shortcut i w ∈ periodicPoints) : Meet i x w := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨a,b⟩ := e
  rw [shortcut_orbit_add,shortcut_orbit_add] at a
  have p := (periodic_track.iterate r).2 u v a
  rw [oddSteps_add,oddSteps_add,p] at b
  exact ⟨p,Nat.add_right_cancel b⟩

theorem along (a : orbit shortcut k x ∈ periodicPoints) (h : k ≤ i) :
    orbit shortcut i x ∈ periodicPoints := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [shortcut_orbit_add]
  exact (periodic_track.iterate r).1 a

theorem before_meeting (a : orbit shortcut k x ∈ periodicPoints) (p : k < t)
    (e : Meet t x w) (f : ∀ i < t, ¬ Meet i x w) :
    ∀ i < t, orbit shortcut i w ∉ periodicPoints := by
  intro i h b
  exact f (max k i) (by omega)
    (retreat e (by omega) (along a (le_max_left _ _)) (along b (le_max_right _ _)))

theorem no_repeat (f : ∀ i < t, orbit shortcut i w ∉ periodicPoints) :
    Set.InjOn (fun i => orbit shortcut i w) ↑(range t) := by
  have ne (i j : ℕ) (h : i < j) (hi : i < t) (e : orbit shortcut i w = orbit shortcut j w) :
      False := by
    apply f i hi
    exact ⟨j-i,by omega,by rw [← shortcut_orbit_add,Nat.add_sub_of_le h.le,← e]⟩
  intro i hi j hj e
  rcases lt_trichotomy i j with h|h|h
  · exact (ne i j h (mem_range.mp hi) e).elim
  · exact h
  exact (ne j i h (mem_range.mp hj) e.symm).elim

theorem transient_square (pw : 0 < w) (f : ∀ i < t, orbit shortcut i w ∉ periodicPoints) :
    (2^t*orbit shortcut t w)^2 < 3*(w*3^oddSteps t w)^2 := by
  have a : ∀ i < t, 1 < orbit shortcut i w := by
    intro i hi
    have u := shortcut_positive pw i
    by_contra! b
    apply f i hi
    rw [show orbit shortcut i w = 1 by omega]
    exact ⟨2,by decide,rfl⟩
  have l := ResidueBounds.error_nonneg pw t
  have h := Rounding.simple_bound pw a (no_repeat f)
  rw [Joint.error_gap] at l h
  exact (Rounding.square_interval pw (shortcut_positive pw t) l h).2

end
end ConjectureLab.Collatz.Spectrum
