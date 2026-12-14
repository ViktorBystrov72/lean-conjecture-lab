module

public import ConjectureLab.CollatzOccupancyCycles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Controlling a transient part of an orbit

On a single forward orbit, two states with a common image
at the same time either coincide or have reached a cycle.
At most H distinct nonperiodic states enter a cycle within H
steps. This estimate does not bound the cycle length.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Occupancy

noncomputable section

open Finset Filter Descent Real

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M H : ℕ} {S : Finset ℕ}
variable {δ K : ℝ}

open Periods

def states (n : ℕ) := Set.range (fun i => orbit shortcut i n)
def enters (H x : ℕ) := x ∉ periodicPoints ∧ orbit shortcut H x ∈ periodicPoints

theorem enters.after (a : enters H x) (h : H ≤ t) :
    orbit shortcut t x ∈ periodicPoints := by
  have u := (periodic_track.iterate (t-H)).1 a.2
  rwa [← shortcut_orbit_add,Nat.add_sub_of_le h] at u

theorem enters.count (h : ↑S ⊆ states n) (a : ∀ x ∈ S, enters H x) : S.card ≤ H := by
  classical
  rcases S.eq_empty_or_nonempty with e|⟨x,hx⟩
  · simp [e]
  have b : ∃ i, orbit shortcut i n ∈ S := by
    obtain ⟨i,rfl⟩ := h hx
    exact ⟨i,hx⟩
  let i := Nat.find b
  have l : orbit shortcut i n ∈ S := Nat.find_spec b
  have sub : S ⊆ (range H).image (fun j => orbit shortcut (i+j) n) := by
    intro y hy
    obtain ⟨j,rfl⟩ := h hy
    have le : i ≤ j := Nat.find_min' b hy
    have e : orbit shortcut (j-i) (orbit shortcut i n) = orbit shortcut j n := by
      rw [← shortcut_orbit_add,Nat.add_sub_of_le le]
    have g : j-i < H := by
      by_contra! u
      have z := (a _ l).after u
      rw [e] at z
      exact (a _ hy).1 z
    exact mem_image.mpr ⟨j-i,mem_range.mpr g,by rw [Nat.add_sub_of_le le]⟩
  exact (card_le_card sub).trans (card_image_le.trans (card_range H).le)

theorem ordered_equal (h : ¬ enters H x)
    (e : orbit shortcut H x = orbit shortcut H (orbit shortcut i x)) :
    x = orbit shortcut i x := by
  rcases i.eq_zero_or_pos with rfl|a
  · rfl
  have b : orbit shortcut H x ∈ periodicPoints :=
    ⟨i,a,by rw [← shortcut_orbit_add,add_comm,shortcut_orbit_add,← e]⟩
  have p : x ∈ periodicPoints := Classical.byContradiction fun m => h ⟨m,b⟩
  exact (periodic_track.iterate H).2 p ((periodic_track.iterate i).1 p) e

theorem orbit_compare (a : x ∈ states n) (b : y ∈ states n) :
    (∃ i, y = orbit shortcut i x) ∨ (∃ i, x = orbit shortcut i y) := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  rcases le_total i j with h|h
  · exact Or.inl ⟨j-i,by rw [← shortcut_orbit_add,Nat.add_sub_of_le h]⟩
  exact Or.inr ⟨i-j,by rw [← shortcut_orbit_add,Nat.add_sub_of_le h]⟩

end
end Occupancy
end ConjectureLab.Collatz
