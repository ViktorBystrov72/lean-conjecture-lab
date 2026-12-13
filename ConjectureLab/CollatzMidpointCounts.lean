module

public import ConjectureLab.CollatzMidpointFactors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Counting simultaneous displacements by separated classes

The bound applies to arbitrary finite lists of distinct pairs,
including pairs from different rows. It bounds the total number
of pairs for an escaping orbit. It does not bound their coordinates.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Midpoints

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open Periods.Intervals

theorem count (pn : 0 < n) (inj : InjectiveOrbit n) (h : 1 ≤ (B:ℝ)*survival n)
    {S : Finset (ℕ × ℕ)} (m : ∀ i ∈ S, Match n i.1 i.2) :
    S.card^20 ≤ 12^20*B^19 := by
  obtain ⟨X,f,g⟩ := representatives pn inj
  have pos := pn.trans (outer_bound h le_rfl)
  let H := 11400*(B.log2+1)
  have time : Enough (B.log2+1) H := Or.inr le_rfl
  have fit : ∀ y ∈ S.image X, 0 ≤ y ∧ y < 0+B := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact ⟨Nat.zero_le _,by simpa using outer_bound h (f i (m i hi)).2.1⟩
  have uniq : Set.InjOn X ↑S :=
    fun i hi j hj e => g _ (m _ hi) _ (m _ hj) (by rw [e]; exact Same.refl _)
  have sep : Set.InjOn (label H) ↑(S.image X) := by
    intro y hy z hz e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    obtain ⟨a,b⟩ := Prod.mk.inj e
    have eq : Same (X i) (X j) := ⟨oddSteps H (X i),by rw [restore,b,restore,a]⟩
    rw [g _ (m i hi) _ (m j hj) eq]
  have q := power pos fit time
  rwa [card_image_of_injOn sep,card_image_of_injOn uniq] at q

theorem total (pn : 0 < n) (inj : InjectiveOrbit n)
    (h : ((n:ℝ)+1)*Real.exp 1300 ≤ B) :
    (finite pn inj).toFinset.card^20 ≤ 12^20*B^19 :=
  count pn inj (threshold pn inj h) fun _ hi => (Set.Finite.mem_toFinset _).mp hi

/-- Each radius may come with its own time and choice of row. -/
theorem radii_count (pn : 0 < n) (inj : InjectiveOrbit n) (h : 1 ≤ (B:ℝ)*survival n)
    {S : Finset ℕ} (m : ∀ u ∈ S, ∃ t, Match n t u) :
    S.card^20 ≤ 12^20*B^19 := by
  choose! T f using m
  let W := fun u => (T u,u)
  have a : Function.Injective W := fun _ _ e => (Prod.mk.inj e).2
  rw [← card_image_of_injective S a]
  apply count pn inj h
  intro i hi
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  exact f _ hu

end
end Midpoints
end ConjectureLab.Collatz
