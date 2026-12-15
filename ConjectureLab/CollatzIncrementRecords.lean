module

public import ConjectureLab.CollatzIncrementSurplus
public import ConjectureLab.CollatzIntervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A sublinear upper bound for the time of a record on an injective orbit
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open InverseMass Periods

theorem orbit_track (a : InjectiveOrbit n) :
    Track (Set.range fun i => orbit shortcut i n) := by
  constructor
  · rintro _ ⟨i,rfl⟩
    exact ⟨i+1,shortcut_orbit_add i 1 n⟩
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ e
  have h : i+1=j+1 := a (by
    change orbit shortcut (i+1) n = orbit shortcut (j+1) n
    rw [shortcut_orbit_add i,shortcut_orbit_add j]
    exact e)
  rw [Nat.add_right_cancel h]

def RecordAt (n i : ℕ) : Prop := ∀ j < i, orbit shortcut j n < orbit shortcut i n

theorem record_power (p : 0 < n) (a : InjectiveOrbit n) (h : RecordAt n i) :
    i^20 ≤ 12^20 * (orbit shortcut i n)^19 := by
  have u : ↑(vertices n i) ⊆ Set.range (fun j => orbit shortcut j n) := by
    intro y e
    obtain ⟨j,_,rfl⟩ := mem_image.mp e
    exact ⟨j,rfl⟩
  have m : ∀ y ∈ vertices n i, 0 ≤ y ∧ y < 0+orbit shortcut i n := by
    intro y e
    obtain ⟨j,b,rfl⟩ := mem_image.mp e
    exact ⟨Nat.zero_le _,by simpa using h j (mem_range.mp b)⟩
  have f := Intervals.track_power (orbit_track a) u (shortcut_positive p i) m
  rwa [vertices,card_image_of_injective _ a,card_range] at f

theorem records (p : 0 < n) (a : InjectiveOrbit n) :
    ∃ I : ℕ → ℕ, Tendsto I atTop atTop ∧
      ∀ B, Flux.Crossing B n (I B) ∧ RecordAt n (I B) := by
  have cross (B : ℕ) : ∃ i, Flux.Crossing B n i := by
    obtain ⟨t,e⟩ := (injectiveOrbit_iff_escape n).mp a (B+1)
    obtain ⟨i,_,q⟩ := Flux.cross_by p (e t le_rfl)
    exact ⟨i,q⟩
  choose I f using cross
  refine ⟨I,tendsto_atTop.mpr ?_,fun B => ⟨f B,fun j l => ((f B).low j l).trans_lt (f B).high⟩⟩
  intro i
  obtain ⟨B,b⟩ := late_time n i
  filter_upwards [eventually_ge_atTop B] with D l
  exact b _ (l.trans (f D).high.le) _ rfl

end
end ConjectureLab.Collatz.Increments
