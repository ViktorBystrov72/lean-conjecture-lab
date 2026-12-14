module

public import ConjectureLab.CollatzFluxIntervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The unique optimal source for 4536 consecutive cutoffs

From 80 through 4615 the first crossing from 27 wins.
Only paths from 1 through 29 enter the certificate. The
other 28 paths are needed for at most seven steps each.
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

theorem other_drops (p : 0 < z) (l : z ≤ 29) (a : z ≠ 27) : Drops 80 z := by
  have check : ∀ v ∈ Icc (1:ℕ) 29, v ≠ 27 → ∃ j ∈ Icc (1:ℕ) 7,
      orbit shortcut j v ≤ v ∧ ∀ k ∈ range j, orbit shortcut k v ≤ 80 := by
    decide +kernel
  obtain ⟨j,b,c,d⟩ := check z (mem_Icc.mpr ⟨p,l⟩) a
  exact ⟨j,(mem_Icc.mp b).1,c,fun k e => d k (mem_range.mpr e)⟩

theorem high_point : orbit shortcut 45 27 = 4616 ∧ oddSteps 45 27 = 33 := by
  decide +kernel

theorem band_27 : Band 80 27 45 29 := by
  refine ⟨by decide,least_from_drops (fun z p l => other_drops p (by omega) l.ne),?_,
    fun z p l => other_drops (by omega) l (by omega)⟩
  rw [carried,high_point.1,Peaks.slope,high_point.2]
  norm_num [supply,gain]

theorem source_27 (a : 80 ≤ B) (b : B < 4616) :
    least B = 27 ∧ ∃ i ≤ 45, Crossing B 27 i ∧
      crest B = carried i 27 ∧ ∀ z j, Optimal B z j ↔ z = 27 ∧ j = i := by
  have h : B < orbit shortcut 45 27 := by rwa [high_point.1]
  obtain ⟨i,l,q⟩ := cross_by band_27.pos h
  have r := band_27.evaluate a h q
  exact ⟨band_27.least_eq a h,i,l,q,((r _ _).mpr ⟨rfl,rfl⟩).attains.symm,r⟩

end
end Flux
end ConjectureLab.Collatz
