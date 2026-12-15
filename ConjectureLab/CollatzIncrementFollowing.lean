module

public import ConjectureLab.CollatzIncrementEscape
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extending every sufficiently deep optimum along a forward orbit
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open InverseMass Periods

/-- All later edges are forced once the initial depth exceeds b. -/
structure Follows (z b : ℕ) : Prop where
  unit : ¬3 ∣ z
  forced : ∀ i D, b + oddSteps (i+1) z < D → Forces (orbit shortcut i z) D

theorem Follows.extend (h : Follows z b) (l : b < d) (a : Optimal d t x z) (i : ℕ) :
    Optimal (d+oddSteps i z) (t+i) x (orbit shortcut i z) := by
  induction i with
  | zero => simpa [orbit,oddSteps] using a
  | succ i ih =>
    have p := h.forced i (d+oddSteps (i+1) z) (by omega)
    rw [oddSteps_add i 1,← Nat.add_assoc] at p
    rw [oddSteps_add i 1,← Nat.add_assoc,← Nat.add_assoc t,shortcut_orbit_add i 1]
    exact p.preserve (unit_orbit h.unit i) (by omega) ih

theorem Follows.bottom (h : Follows z b) (l : b < d) (a : Optimal d t x z) :
    Bottom x := by
  refine bottom_no_drop.mpr fun k g => ?_
  have p := h.unit
  obtain ⟨i,y,r⟩ := read_exists (show 0 < z by omega) k
  have q := path_to_odd (show 0 < z by omega) r.1 r.2
  have m := h.extend l a i
  rw [q.1,q.2] at m
  exact (min_retain m r.2).2 (g.later (by have := a.odd; omega) (by omega))

theorem Follows.tail (h : Follows z b) (t : ℕ) :
    Follows (orbit shortcut t z) (b+oddSteps t z) := by
  refine ⟨unit_orbit h.unit _,fun i D l => ?_⟩
  rw [← shortcut_orbit_add]
  apply h.forced
  rwa [Nat.add_assoc t,oddSteps_add t,← Nat.add_assoc]

theorem escape_follows (u : ¬3 ∣ n) (a : InjectiveOrbit n) :
    ∃ b, ∀ i ≥ b, Follows (orbit shortcut i n) (oddSteps i n) := by
  obtain ⟨b,f⟩ := escape_forces u a
  refine ⟨b,fun i l => ⟨unit_orbit u i,fun j D h => ?_⟩⟩
  rw [← shortcut_orbit_add]
  apply f _ (by omega)
  rwa [Nat.add_assoc i,oddSteps_add i]

end
end ConjectureLab.Collatz.Increments
