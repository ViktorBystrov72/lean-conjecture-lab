module

public import ConjectureLab.CollatzFluxAsymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Eliminating sources across a range of cutoffs

An optimal path cannot return to or below its start before
reaching its endpoint. A short descent bounded by A therefore
rules out that source for every cutoff at least A.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Flux

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

open Midpoints

variable {H : ℕ} {A : Finset ℕ}

open Peaks

variable {F G : ℕ → ℝ} {α β : ℝ}

variable {C : Finset ℕ}

structure Optimal (B x t : ℕ) : Prop where
  pos : 0 < x
  high : B < orbit shortcut t x
  attains : carried t x = crest B

theorem optimal_exists (B : ℕ) : ∃ x t, Optimal B x t := by
  obtain ⟨y,h,a⟩ := (exact_tail B).1
  have l := Nat.zero_lt_of_lt h
  exact ⟨_,_,root_pos l,by rwa [read l],(full_origin l).symm.trans a⟩

theorem Optimal.first (w : Optimal B x t) : Crossing B x t :=
  tail_first w.pos w.high w.attains

theorem Optimal.bounds (w : Optimal B x t) : least B ≤ x ∧ crest B ≤ supply x := by
  refine ⟨Above.lower ⟨w.pos,t,w.high⟩,?_⟩
  rw [← w.attains,← carried_start]
  exact (carried_strict w.pos).antitone (Nat.zero_le _)

theorem Optimal.rises (w : Optimal B x t) (p : 0 < i) (a : i ≤ t) :
    x < orbit shortcut i x := by
  by_contra! l
  let z := orbit shortcut i x
  have b : 0 < z := shortcut_positive w.pos i
  have q : carried i x < supply z :=
    ((carried_strict w.pos p).trans_eq (carried_start x)).trans_le (supply_anti b l)
  have g : Peaks.slope i x ^ 2 < 1 := by
    apply lt_of_mul_lt_mul_right _ (supply_pos b).le
    rwa [one_mul]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le a
  have h := w.high
  rw [shortcut_orbit_add] at h
  have e : carried (i+j) x = Peaks.slope i x ^ 2 * carried j z := by
    rw [carried,carried,slope_add,shortcut_orbit_add,mul_pow,mul_assoc]
  exact w.attains.not_lt ((e.trans_lt
    (mul_lt_of_lt_one_left (carried_pos b j) g)).trans_le (path_le_crest b h))

def Drops (A z : ℕ) : Prop :=
  ∃ j > 0, orbit shortcut j z ≤ z ∧ ∀ k < j, orbit shortcut k z ≤ A

theorem Drops.exclude (a : Drops n z) (l : n ≤ B) (h : Optimal B z t) : False := by
  obtain ⟨j,p,d,g⟩ := a
  rcases lt_or_ge t j with s|s
  · exact h.high.not_ge ((g t s).trans l)
  exact d.not_gt (h.rises p s)

end
end Flux
end ConjectureLab.Collatz
