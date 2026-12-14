module

public import ConjectureLab.CollatzDescentResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Replacing exit sources by their path minima

For every outward edge take a path paying for its extra mass.
Start the path at its lowest vertex instead. This keeps the
same first exit and gives distinct sources for different edges.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M : ℕ} {S : Finset ℕ}

open Flux

def Source (B y x : ℕ) : Prop :=
  extra B y ≤ supply x ∧ ∃ t, Exit B y x t ∧ Stays t x

theorem source_exists (a : y ∈ outward B) : ∃ x, Source B y x := by
  obtain ⟨z,⟨t,e⟩,h⟩ := exit_source a
  obtain ⟨i,b,w⟩ := valley_hit t z
  have p : 0 < valley t z := by rw [w]; exact shortcut_positive e.path.1 i
  have l (j : ℕ) : orbit shortcut j (valley t z) = orbit shortcut (i+j) z := by
    rw [w,shortcut_orbit_add]
  have u : valley t z ≤ z := valley_le (Nat.zero_le _)
  refine ⟨_,h.trans (supply_anti p u),t-i,⟨a,⟨p,?_⟩,?_⟩,?_⟩
  · intro j g
    rw [l]
    exact e.path.2 _ (by omega)
  · rw [l,Nat.add_sub_of_le b,e.hit]
  intro j g
  rw [l]
  exact valley_le (by omega)

theorem source_family (B : ℕ) : ∃ f : ℕ → ℕ, Set.InjOn f ↑(outward B) ∧
    ∀ y ∈ outward B, Source B y (f y) := by
  classical
  have a (y : ℕ) : ∃ x, y ∈ outward B → Source B y x := by
    by_cases h : y ∈ outward B
    · obtain ⟨z,k⟩ := source_exists h
      exact ⟨z,fun _ => k⟩
    exact ⟨0,fun p => (h p).elim⟩
  choose f hf using a
  refine ⟨f,?_,hf⟩
  intro x hx y hy e
  obtain ⟨i,v,_⟩ := (hf x hx).2
  obtain ⟨j,l,_⟩ := (hf y hy).2
  rw [e] at v
  exact (v.unique l).1

theorem Source.bounds (a : Source B y x) : least B ≤ x ∧ x ≤ B := by
  obtain ⟨_,t,e,_⟩ := a
  exact ⟨Above.lower ⟨e.path.1,t+1,e.above⟩,e.before (Nat.zero_le _)⟩

theorem Source.pay (a : Source B y x) (p : 0 < M) (b : M ≤ least B) :
    extra B y ≤ fast B x + criticalWeight x / (M:ℝ)^saving := by
  have l := b.trans a.bounds.1
  obtain ⟨h,t,e,g⟩ := a
  apply h.trans
  rcases lt_or_ge t (Nat.log 2 x) with u|u
  · exact le_add_of_le_of_nonneg (supply_fast e.path.1 u e.above)
      (div_nonneg (weight_nonneg x) (by positivity))
  exact le_add_of_nonneg_of_le (fast_nonneg _ _) (slow_le p l (fun i t => g i (t.trans u)))

end
end Descent
end ConjectureLab.Collatz
