module

public import ConjectureLab.CollatzIncrementConsecutive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Late alternative parents on an injective orbit have no small ancestors
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open InverseMass Periods

theorem join_once (a : InjectiveOrbit n) (x : ℕ) :
    ∃ b, ∀ i ≥ b, ∀ y, shortcut y = orbit shortcut (i+1) n →
      ∀ t, orbit shortcut t x = y → y = orbit shortcut i n := by
  by_cases h : ∃ j b, orbit shortcut j x = orbit shortcut b n
  · obtain ⟨j,b,p⟩ := h
    refine ⟨b,fun i l y e t f => ?_⟩
    have g : orbit shortcut (t+1) x = orbit shortcut (i+1) n := by
      rw [shortcut_orbit_add t 1,f]; exact e
    have r : b+(t+1)=i+1+j := a (by
      change orbit shortcut (b+(t+1)) n = orbit shortcut (i+1+j) n
      rw [shortcut_orbit_add b,← p,← shortcut_orbit_add,add_comm j,
        shortcut_orbit_add (t+1),g,← shortcut_orbit_add])
    rw [← f,show t=j+(i-b) by omega,shortcut_orbit_add j,p,
      ← shortcut_orbit_add,Nat.add_sub_of_le l]
  refine ⟨0,fun i _ y e t f => (h ⟨t+1,i+1,?_⟩).elim⟩
  rw [shortcut_orbit_add t 1,f]
  exact e

theorem detour_floor (a : InjectiveOrbit n) (m : ℕ) :
    ∃ b, ∀ i ≥ b, ∀ y, shortcut y = orbit shortcut (i+1) n →
      y ≠ orbit shortcut i n → InverseMass.Floor m y := by
  choose f hf using join_once a
  refine ⟨(range m).sup f,fun i l y e ne x t p => ?_⟩
  by_contra! h
  exact ne (hf x i ((le_sup (f:=f) (mem_range.mpr h)).trans l) y e t p)

theorem score_floor (p : Path t d x y) (h : y ∉ periodicPoints)
    (b : InverseMass.Floor (32^k) y) :
    score d t x y ≤ 2600*(243/256:ℝ)^k * y := by
  rcases Nat.eq_zero_or_pos d with rfl|l
  · have m : x = 2^t*y := image_of_path p
    rw [score,m]
    push_cast
    field_simp
    rw [sub_self,mul_zero]
    positivity
  have u : ¬3 ∣ y := by rw [← p.1]; exact unit_target (by rw [p.2]; exact l)
  linarith only [largest l p,finite_mass u l,transient_total u h b,(correction_bounds l u).1]

end
end ConjectureLab.Collatz.Increments
