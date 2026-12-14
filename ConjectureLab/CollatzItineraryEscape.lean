module

public import ConjectureLab.CollatzItineraryWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# An orbit escapes if and only if it contains all catalogue lists

Every state starts at most one list of each length. On a bounded
orbit the number of possible lists of any fixed length is bounded
by the number of available states.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Itinerary
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions

variable {x a b c d n : ℕ} {v w : List ℕ}

open scoped Classical in
def symbol (x : ℕ) := if h : Visit x then x/3^h.choose else 0

def record : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, x => symbol x :: record n (nextVisit x)

theorem word_code (m : c ∈ words) (h : x/3^a=c) :
    ∃ i < 27, Code (ref i) x ∧ c=ref i+1 := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
  obtain ⟨l,p,u,_⟩ := phase_table i
  exact ⟨_,l,⟨p,a,h.trans u⟩,u⟩

theorem symbol_eq (m : c ∈ words) (h : x/3^a=c) : symbol x = c := by
  have u : Visit x := ⟨a,h ▸ m⟩
  rw [symbol,dite_eq_left u]
  obtain ⟨i,l,p,q⟩ := word_code m h
  obtain ⟨j,k,s,r⟩ := word_code u.choose_spec rfl
  rw [q,Tally.unique reference l k p s]
  exact r

theorem Chain.record_eq (g : Chain x a c w) : record (w.length+1) x = c :: w := by
  induction g with
  | single _ m h => exact congrArg (· :: []) (symbol_eq m h)
  | @extend x a b t i j w hop _ ih =>
    have fst := symbol_eq (List.get_mem words i) (show x/3^a=word i from hop.first)
    rw [List.length_cons,record,fst,nextVisit,hop.jump]
    exact congrArg (word i :: ·) ih

theorem Chain.end_visit (g : Chain x a c w) :
    Visit (orbit nextVisit w.length x) ∧ 8192 ≤ orbit nextVisit w.length x := by
  induction g with
  | single p m h => exact ⟨⟨_,h ▸ m⟩,p⟩
  | extend hop _ ih =>
    rw [List.length_cons,orbit,nextVisit,hop.jump]
    exact ih

theorem Begins.record_eq (p : Begins x v) : record v.length x = v := by
  obtain ⟨a,c,w,rfl,g⟩ := p
  exact g.record_eq

theorem escape_iff_lists (x : ℕ) :
    InjectiveOrbit x ↔ ∀ n : ℕ, ∀ v ∈ catalogue (n+1), ∃ j, Begins (path x j) v := by
  constructor
  · intro inj n v m
    obtain ⟨K,J,h⟩ := escape_windows inj n
    obtain ⟨_,t,_,p⟩ := (h J le_rfl v).mp m
    exact ⟨_,p⟩
  · intro h
    by_contra rep
    obtain ⟨B,u⟩ := bounded_of_repeat rep
    have sub : catalogue (B+1) ⊆ (range (B+1)).image (record (B+1)) := by
      intro v m
      obtain ⟨j,p⟩ := h B v m
      have q := p.record_eq
      rw [(mem_catalogue m).1] at q
      exact mem_image.mpr ⟨path x j,mem_range.mpr (Nat.lt_succ_of_le (u j)),q⟩
    have l := (card_le_card sub).trans card_image_le
    rw [catalogue_card,card_range] at l
    omega


end
end Itinerary
end ConjectureLab.Collatz
