module

public import ConjectureLab.CollatzIncrementTransport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The limiting fraction along a forward orbit
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open InverseMass Periods

def fraction (y : ℕ) := if 3 ∣ y then (0:ℝ) else share y

def summit (n : ℕ) : ℝ := ⨆ i, fraction (orbit shortcut i n)

theorem fraction_eq (u : ¬3 ∣ y) : fraction y = share y := ite_eq_right u

theorem fraction_range (y : ℕ) : 0 ≤ fraction y ∧ fraction y ≤ 1 := by
  by_cases u : 3 ∣ y
  · simp [fraction,u]
  rw [fraction_eq u]
  exact ⟨(by have := unit_pos u; positivity : (0:ℝ) ≤ 1/(16*y)).trans
    (share_bounds u).1,(share_bounds u).2⟩

theorem fraction_steps (n : ℕ) : Monotone fun i => fraction (orbit shortcut i n) := by
  intro i j l
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le l
  dsimp only
  rw [shortcut_orbit_add i]
  by_cases u : 3 ∣ orbit shortcut i n
  · rw [fraction,ite_eq_left u]
    exact (fraction_range _).1
  rw [fraction_eq u,fraction_eq (unit_orbit u s)]
  exact share_mono u (show Path s (oddSteps s _) _ _ from ⟨rfl,rfl⟩)

theorem fraction_bounded (n : ℕ) :
    BddAbove (Set.range fun i => fraction (orbit shortcut i n)) := by
  exact ⟨1,by rintro _ ⟨i,rfl⟩; exact (fraction_range _).2⟩

theorem summit_tendsto (p : 0 < n) :
    Tendsto (fun i => share (orbit shortcut i n)) atTop (nhds (summit n)) :=
  (tendsto_atTop_ciSup (fraction_steps n) (fraction_bounded n)).congr'
    ((late_unit p).mono fun _ u => fraction_eq u)

theorem summit_range (p : 0 < n) : 0 < summit n ∧ summit n ≤ 1 := by
  obtain ⟨i,u⟩ := unit_tail p
  have b : fraction (orbit shortcut i n) ≤ summit n := le_ciSup (fraction_bounded n) i
  rw [fraction_eq u] at b
  refine ⟨lt_of_lt_of_le ?_ ((share_bounds u).1.trans b),ciSup_le fun _ => (fraction_range _).2⟩
  have := unit_pos u
  positivity

theorem summit_escape (p : 0 < n) (a : InjectiveOrbit n) : summit n ≤ 3/7 := by
  apply le_of_tendsto (summit_tendsto p)
  refine (late_unit p).mono fun i u => ?_
  change share (orbit shortcut i n) ≤ _
  have h := below_three_sevenths u (ceiling_bounds u).2 (gap u (off_cycle (a.tail i)))
  rw [share,div_le_iff₀ (unit_pos u)]
  linarith only [h]

theorem summit_one (p : 0 < n) : summit n = 1 ↔ ¬InjectiveOrbit n := by
  constructor
  · intro h a
    have := summit_escape p a
    linarith
  intro h
  obtain ⟨i,b⟩ := eventually_periodic h
  refine tendsto_nhds_unique (summit_tendsto p) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop i,late_unit p] with j l u
  rw [share,on_cycle u (b j l),div_self (unit_pos u).ne']

theorem summit_tail (p : 0 < n) (i : ℕ) : summit (orbit shortcut i n) = summit n := by
  apply tendsto_nhds_unique (summit_tendsto (shortcut_positive p i))
  apply ((tendsto_add_atTop_iff_nat i).mpr (summit_tendsto p)).congr'
  exact Eventually.of_forall fun j => by simp only [Nat.add_comm j i,shortcut_orbit_add]

end
end ConjectureLab.Collatz.Increments
