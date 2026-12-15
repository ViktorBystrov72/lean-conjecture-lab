module

public import ConjectureLab.CollatzSpectrumRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An exact census by endpoint and number of odd steps
-/

@[expose] public section
namespace ConjectureLab.Collatz.Spectrum

open Finset Filter Partners Frontier Savings
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


def targets (n B D : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (range (D+1)).sigma (row n B)

theorem mem_targets : (⟨j,w⟩ : Σ _ : ℕ, ℕ) ∈ targets n B D ↔
    j ≤ D ∧ w ∈ row n B j := by
  simp only [targets,mem_sigma,mem_range,Nat.lt_succ_iff]

/-- A cutoff on the odd count may come from the available time or
from an independent estimate on the rows, whichever is smaller. -/
theorem decompose (h : ∀ y ∈ pool n B k, oddSteps k y ≤ D) :
    (pool n B k).card = ∑ j ∈ range (D+1), ∑ w ∈ row n B j, Census.size k j w := by
  let f := fun a : Σ _ : ℕ, ℕ => Census.fibre k a.1 a.2
  have e : pool n B k = (targets n B D).biUnion f := by
    ext y
    rw [mem_biUnion]
    constructor
    · intro a
      exact ⟨⟨_,_⟩,mem_targets.mpr ⟨h y a,at_cut a⟩,Census.mem.mpr ⟨rfl,rfl⟩⟩
    rintro ⟨⟨j,w⟩,a,b⟩
    exact (cut_iff (Census.mem.mp b)).mpr (mem_targets.mp a).2
  have d : (targets n B D : Set (Σ _ : ℕ, ℕ)).PairwiseDisjoint f := by
    rintro ⟨j,w⟩ _ ⟨i,z⟩ _ ne
    refine disjoint_left.mpr fun x a b => ne ?_
    obtain ⟨rfl,rfl⟩ := Census.mem.mp (show x ∈ Census.fibre k j w from a)
    obtain ⟨rfl,rfl⟩ := Census.mem.mp (show x ∈ Census.fibre k i z from b)
    rfl
  rw [e,card_biUnion d,targets,sum_sigma]
  rfl

theorem by_time (n B k : ℕ) :
    (pool n B k).card = ∑ j ∈ range (k+1), ∑ w ∈ row n B j, Census.size k j w :=
  decompose fun y _ => oddSteps_le k y

theorem Bound.census (h : Bound n B D) (k : ℕ) :
    (pool n B k).card = ∑ j ∈ range (D+1), ∑ w ∈ row n B j, Census.size k j w :=
  decompose fun _ a => h (at_cut a)

end
end ConjectureLab.Collatz.Spectrum
