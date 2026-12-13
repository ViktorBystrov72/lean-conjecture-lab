module

public import ConjectureLab.CollatzItineraryPieces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Exactly nine times the length

The length n label lists classify the pieces of the cut partition.
For positive n each list occurs at exactly one of its left endpoints.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Itinerary
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions

def route : ℕ → ℚ → List ℕ
  | 0, _ => []
  | n+1, x => label x :: route n (move x)

def catalogue (n : ℕ) := (cuts n).image (route n)

variable {x y : ℚ} {n : ℕ} {w : List ℕ}

theorem route_length (n : ℕ) (x : ℚ) : (route n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [route,List.length_cons,ih]

theorem route_eq_iff (u : Domain x) (v : Domain y) (l : x ≤ y) :
    route n x = route n y ↔ Clear n x y := by
  induction n generalizing x y with
  | zero => simp [route,Clear,cuts]
  | succ n ih =>
    rw [route,route,List.cons.injEq]
    cases n with
    | zero =>
      exact ⟨fun h => label_clear u v h.1,fun h => ⟨h.label_eq u v l,rfl⟩⟩
    | succ n =>
      constructor
      · rintro ⟨a,b⟩
        have p := b
        rw [route,route,List.cons.injEq] at p
        have r := row_unique u v a p.1
        exact clear_of_next u v r ((ih u.move_mem v.move_mem (move_le l r)).mp b)
      · intro h
        exact ⟨h.label_eq u v l,(ih u.move_mem v.move_mem
          (move_le l (h.row_eq v l))).mpr (h.next u v l)⟩

theorem route_inj (n : ℕ) : Set.InjOn (route n) ↑(cuts n) := by
  have aux {a b : ℚ} (p : a ∈ cuts n) (q : b ∈ cuts n) (l : a ≤ b)
      (h : route n a = route n b) : b ≤ a :=
    (route_eq_iff (mem_cuts p).1 (mem_cuts q).1 l).mp h b q le_rfl
  intro x m y k h
  rcases le_total x y with l|l
  · exact le_antisymm l (aux m k l h)
  · exact le_antisymm (aux k m l h.symm) l

theorem catalogue_card (n : ℕ) : (catalogue n).card = 9*n := by
  rw [catalogue,card_image_of_injOn (route_inj n),cuts_card]

theorem route_mem (u : Domain x) : route (n+1) x ∈ catalogue (n+1) := by
  obtain ⟨c,m,l,r⟩ := u
  let s := (cuts (n+1)).filter (· ≤ x)
  have p : (c : ℚ) ∈ s :=
    mem_filter.mpr ⟨starts_sub _ (mem_starts.mpr ⟨_,m,rfl⟩),l⟩
  obtain ⟨z,mz,best⟩ := exists_max_image s id ⟨_,p⟩
  obtain ⟨a,b⟩ := mem_filter.mp mz
  refine mem_image.mpr ⟨z,a,(route_eq_iff (mem_cuts a).1 ⟨_,m,l,r⟩ b).mpr ?_⟩
  exact fun y i j => best y (mem_filter.mpr ⟨i,j⟩)

theorem mem_catalogue (m : w ∈ catalogue n) :
    w.length = n ∧ ∃ x, Domain x ∧ route n x = w := by
  obtain ⟨x,mx,rfl⟩ := mem_image.mp m
  exact ⟨route_length _ _,x,(mem_cuts mx).1,rfl⟩


end
end Itinerary
end ConjectureLab.Collatz
