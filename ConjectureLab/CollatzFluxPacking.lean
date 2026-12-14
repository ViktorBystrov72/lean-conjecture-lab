module

public import ConjectureLab.CollatzFluxForest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Size of the forest and a bound using any lower cutoff

Choose one maximizing start per exit. These starts are
different. Excluding exits from a small initial interval
therefore bounds the minimum by a reciprocal tail.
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

theorem forest_size {S : Finset (ℕ × ℕ × ℕ)}
    (a : ∀ p ∈ S, Exit B p.1 p.2.1 p.2.2) : S.card ≤ B := by
  have m : ∀ p ∈ S, p.2.1 ∈ Icc 1 B := fun p h => (a p h).path.2 0 (Nat.zero_le _)
  have j : Set.InjOn (fun p : ℕ × ℕ × ℕ => p.2.1) ↑S := by
    rintro ⟨x,z,i⟩ h ⟨y,w,t⟩ l e
    change z = w at e
    subst w
    have g := (a (x,z,i) h).unique (a (y,z,t) l)
    exact Prod.ext g.1 (Prod.ext rfl g.2)
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card_of_injOn _ m j

theorem exit_source (a : x ∈ outward B) : ∃ z, (∃ t, Exit B x z t) ∧ extra B x ≤ supply z := by
  obtain ⟨z,t,h,e⟩ := exit_max a
  refine ⟨z,⟨t,h⟩,?_⟩
  rw [extra,e]
  exact (sub_le_self _ (supply_nonneg _)).trans
    (((carried_strict h.path.1).antitone (Nat.zero_le _)).trans_eq (carried_start z))

theorem distinct_sources (B : ℕ) :
    ∃ f : ℕ → ℕ, Set.InjOn f ↑(outward B) ∧ ∀ x ∈ outward B,
      (∃ t, Exit B x (f x) t) ∧ extra B x ≤ supply (f x) := by
  classical
  have a (x : ℕ) : ∃ z, x ∈ outward B → (∃ t, Exit B x z t) ∧ extra B x ≤ supply z := by
    by_cases h : x ∈ outward B
    · obtain ⟨z,g⟩ := exit_source h
      exact ⟨z,fun _ => g⟩
    exact ⟨0,fun m => (h m).elim⟩
  choose f hf using a
  refine ⟨f,?_,hf⟩
  intro x hx y hy e
  obtain ⟨i,p⟩ := (hf _ hx).1
  obtain ⟨j,q⟩ := (hf _ hy).1
  rw [e] at p
  exact (p.unique q).1

theorem optimum_upper (l : k ≤ B) (a : ∀ x z t, Exit B x z t → k < z) :
    optimum B ≤ (1:ℝ)/(k+1) := by
  obtain ⟨f,j,h⟩ := distinct_sources B
  have s : (outward B).image f ⊆ Ico (k+1) (B+1) := by
    intro z m
    obtain ⟨x,p,rfl⟩ := mem_image.mp m
    obtain ⟨t,c⟩ := (h x p).1
    exact mem_Ico.mpr ⟨a _ _ _ c,Nat.lt_succ_of_le (c.before (Nat.zero_le _))⟩
  have w : ∑ x ∈ outward B, extra B x ≤ ∑ z ∈ Ico (k+1) (B+1), supply z := by
    apply (sum_le_sum (fun x m => (h x m).2)).trans
    rw [← sum_image j]
    exact sum_le_sum_of_subset_of_nonneg s fun _ _ _ => supply_nonneg _
  rw [optimum_eq,← supply_tail B,← supply_tail k,
    ← sum_range_add_sum_Ico _ (Nat.succ_le_succ l)]
  linarith only [w]

end
end Flux
end ConjectureLab.Collatz
