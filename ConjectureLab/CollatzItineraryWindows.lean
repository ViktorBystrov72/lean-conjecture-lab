module

public import ConjectureLab.CollatzItineraryHeads
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A complete language in every sufficiently high window

The window for start positions depends only on the list length.
Every catalogue list begins in that window, and all lists of the
same length beginning there belong to the catalogue.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Itinerary
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions

variable {v : List ℕ} {x n K : ℕ}

def Begins (x : ℕ) (v : List ℕ) : Prop := ∃ a, Reads x a v

theorem bounded_list (m : v ∈ catalogue (n+1)) :
    ∃ K B : ℕ, ∀ x ≥ B, ∃ t ≤ K, Begins (path x t) v := by
  obtain ⟨z,_,f⟩ := forcing_head m
  obtain ⟨k,g⟩ := bounded_head z
  obtain ⟨B,b⟩ := g (24*n+12)
  refine ⟨k,B,fun x hi => ?_⟩
  obtain ⟨t,lt,a,l,e⟩ := b x hi
  exact ⟨t,lt,_,f _ _ l e⟩

theorem bounded_set (s : Finset (List ℕ)) (h : s ⊆ catalogue (n+1)) :
    ∃ K B : ℕ, ∀ x ≥ B, ∀ v ∈ s, ∃ t ≤ K, Begins (path x t) v := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | @insert w s _ ih =>
    obtain ⟨k,b,r⟩ := ih (Subset.trans (subset_insert _ _) h)
    obtain ⟨l,a,q⟩ := bounded_list (h (mem_insert_self _ _))
    refine ⟨max k l,max b a,fun x hi v m => ?_⟩
    rcases mem_insert.mp m with rfl|m
    · obtain ⟨t,p,u⟩ := q x ((le_max_right _ _).trans hi)
      exact ⟨t,p.trans (le_max_right _ _),u⟩
    · obtain ⟨t,p,u⟩ := r x ((le_max_left _ _).trans hi) v m
      exact ⟨t,p.trans (le_max_left _ _),u⟩

theorem window_exact (n : ℕ) : ∃ K B : ℕ, ∀ x ≥ B, ∀ v : List ℕ,
    v ∈ catalogue (n+1) ↔ v.length=n+1 ∧ ∃ t ≤ K, Begins (path x t) v := by
  obtain ⟨k,b,r⟩ := bounded_set (catalogue (n+1)) (Subset.refl _)
  let L := 2^20*3^(48*n)
  refine ⟨k,max b (2^k*L),fun x hi v => ⟨fun m => ⟨(mem_catalogue m).1,
    r x ((le_max_left _ _).trans hi) v m⟩,?_⟩⟩
  rintro ⟨len,t,l,a,u⟩
  have big : L ≤ path x t := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos t)
    calc
      _ ≤ 2^k*L := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) l)
      _ ≤ x := (le_max_right _ _).trans hi
      _ ≤ 3^oddSteps t x*x := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ _ := (shortcut_envelope t x).1
  exact u.listed len (large_depth u big)

theorem escape_windows (inj : InjectiveOrbit x) (n : ℕ) :
    ∃ K J : ℕ, ∀ j ≥ J, ∀ v : List ℕ, v ∈ catalogue (n+1) ↔
      v.length=n+1 ∧ ∃ t ≤ K, Begins (path x (j+t)) v := by
  obtain ⟨K,B,f⟩ := window_exact n
  obtain ⟨J,high⟩ := (injectiveOrbit_iff_escape _).mp inj B
  refine ⟨K,J,fun j l v => ?_⟩
  simpa only [path,shortcut_orbit_add] using f (orbit shortcut j x) (high j l) v


end
end Itinerary
end ConjectureLab.Collatz
