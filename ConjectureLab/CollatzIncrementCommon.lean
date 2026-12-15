module

public import ConjectureLab.CollatzIncrementSurvivors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One time threshold for all later inverse depth profiles
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open InverseMass Periods

theorem periodic_follows (p : 0 < z) (q : z ∈ periodicPoints) :
    ∃ b, Follows z b := by
  obtain ⟨r,N,c⟩ := top_exists q p
  have reach (y : ℕ) : ∃ b, y ∈ vertices z r → ∀ d ≥ b, 3*(y:ℝ)/7 < correction d y := by
    by_cases h : y ∈ vertices z r
    · have u := c.lap.unit_three h
      have b : 3*(y:ℝ)/7 < ceiling y := by
        rw [on_cycle u (c.lap.sub h)]
        linarith only [unit_pos u]
      obtain ⟨B,f⟩ := eventually_atTop.mp ((correction_limit u).eventually (lt_mem_nhds b))
      exact ⟨B,fun _ => f⟩
    exact ⟨0,fun m => (h m).elim⟩
  choose f hf using reach
  refine ⟨(vertices z r).sup f,c.lap.unit_three c.lap.start,fun i D l => ?_⟩
  have a := c.lap.visit i
  have h := c.lap.after a
  exact high_forces (c.lap.sub a) (c.lap.unit_three h) (hf _ h _
    ((le_sup (f:=f) h).trans (by omega)))

theorem late_base (p : 0 < n) (k : ℕ) :
    ∃ i b, b+k < oddSteps i n ∧ Follows (orbit shortcut i n) b := by
  by_cases a : InjectiveOrbit n
  · obtain ⟨t,r⟩ := odd_clock p (k+1)
    have u := unit_target (show 0 < oddSteps t n by omega)
    obtain ⟨j,f⟩ := escape_follows u (a.tail t)
    refine ⟨t+j,oddSteps j (orbit shortcut t n),?_,?_⟩
    · rw [oddSteps_add t,r]; omega
    rw [shortcut_orbit_add t]
    exact f j le_rfl
  obtain ⟨i,r,l,e⟩ := (repeated_iff_cycle n).mp a
  have g := shortcut_positive p i
  obtain ⟨b,h⟩ := periodic_follows g ⟨r,l,e⟩
  obtain ⟨s,f⟩ := odd_clock g (b+k+1)
  have m : orbit shortcut (r*s) (orbit shortcut i n) = orbit shortcut i n :=
    returns_mul e s
  have le : s ≤ r*s := Nat.le_mul_of_pos_left s l
  have q : oddSteps s (orbit shortcut i n) ≤ oddSteps (r*s) (orbit shortcut i n) := by
    obtain ⟨j,z⟩ := Nat.exists_eq_add_of_le le
    rw [z,oddSteps_add]
    omega
  refine ⟨i+r*s,b,?_,?_⟩
  · rw [oddSteps_add i]; omega
  rwa [shortcut_orbit_add i,m]

theorem common_time (p : 0 < n) (k : ℕ) :
    ∃ B, ∀ i ≥ B, ∀ d t x, oddSteps i n ≤ d+k →
      Optimal d t x (orbit shortcut i n) →
      Bottom x ∧ ∀ j, Optimal (d+oddSteps j (orbit shortcut i n))
        (t+j) x (orbit shortcut (i+j) n) := by
  obtain ⟨B,b,l,h⟩ := late_base p k
  refine ⟨B,fun i u d t x e a => ?_⟩
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le u
  rw [oddSteps_add B] at e
  rw [shortcut_orbit_add B] at a
  have f := h.tail s
  refine ⟨f.bottom (by omega) a,fun j => ?_⟩
  rw [shortcut_orbit_add (B+s),shortcut_orbit_add B]
  exact f.extend (by omega) a j

end
end ConjectureLab.Collatz.Increments
