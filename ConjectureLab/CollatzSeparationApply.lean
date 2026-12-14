module

public import ConjectureLab.CollatzSeparationLocations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Boundary circuits forced on escaping trajectories

Both the first length admitting a hit on an escaping tail and every
sufficiently late sharp record give a separated return. Positions of
last crossings increase strictly at sharp records.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Separation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers

variable {n p u x k l y B i j q v : ℕ}

theorem return_base (h : Return p u x k l y) (r : Record p u) (f : Fresh p x) :
    Base (track x k) p u :=
  ⟨h.lap,Nat.zero_lt_of_lt (binary_longer r.gap),fun _ hi => track_pos h hi.le,
    fresh_free r h f⟩

theorem sharp_base (h : Return p u x k l y) (s : Sharp p u) : Base (track x k) p u :=
  ⟨h.lap,Nat.zero_lt_of_lt (binary_longer s.gap),fun _ hi => track_pos h hi.le,sharp_free h s⟩

theorem cycle_base (back : orbit shortcut p x = x) (r : Record p (oddSteps p x))
    (px : 0 < x) : Base (fun i => orbit shortcut i x) p (oddSteps p x) := by
  have w : weight (fun i => orbit shortcut i x) p = oddSteps p x := by
    have c := track_weight x p p
    rw [min_self,weight] at c
    rw [weight,← c]
    apply sum_congr rfl
    intro i hi
    have lt := mem_range.mp hi
    rw [track_first _ _ lt.le,track_first _ _ lt]
  have edge (i : ℕ) : Allowed (orbit shortcut i x) (orbit shortcut (i+1) x) := by
    rw [shortcut_orbit_add]
    exact shortcut_allowed _
  exact ⟨⟨fun i _ => edge i,back,w⟩,Nat.zero_lt_of_lt (binary_longer r.gap),
    fun i _ => shortcut_positive px i,cycle_free back r px⟩

theorem last_advances (s : Sharp p u) (later : Last p u (orbit shortcut j n))
    (lt : q < p) (lo : 3^v < 2^q) (earlier : Over q v (orbit shortcut i n)) : i < j := by
  by_contra! le
  apply independence later s lt lo (i-j)
  rwa [← shortcut_orbit_add,Nat.add_sub_of_le le]

theorem first_escape (pn : 0 < n) (inj : InjectiveOrbit n) :
    ∃ p u i k l y, Record p u ∧ Initial p n ∧ Last p u (orbit shortcut i n) ∧
      Return p u (orbit shortcut i n) k l y ∧ Base (track (orbit shortcut i n) k) p u := by
  obtain ⟨p,u,j,r,s,o⟩ := earliest_record pn
  let x := orbit shortcut j n
  obtain ⟨t,now,later⟩ := last_index (fun i => Over p u (orbit shortcut i x)) o
    (eventually_under (inj.tail j) (shortcut_positive pn j) r.gap)
  have h : Last p u (orbit shortcut (j+t) n) := by
    rw [shortcut_orbit_add]
    exact ⟨now,fun i hi => by rw [← shortcut_orbit_add]; exact later i hi⟩
  obtain ⟨k,l,y,a⟩ := h.returns
  exact ⟨p,u,j+t,k,l,y,r,s,h,a,return_base a r (s _)⟩

theorem all_sharp (pn : 0 < n) (inj : InjectiveOrbit n) (B : ℕ) :
    ∃ Q, ∀ p u, Q < p → Sharp p u →
      ∃ i k l y, Last p u (orbit shortcut i n) ∧ Return p u (orbit shortcut i n) k l y ∧
        Base (track (orbit shortcut i n) k) p u ∧
        ∀ j ≤ p, B < track (orbit shortcut i n) k j := by
  obtain ⟨Q,h⟩ := all_records pn inj B
  refine ⟨Q,fun p u lt s => ?_⟩
  obtain ⟨i,k,l,y,f,a,high⟩ := h p u lt s.toRecord
  exact ⟨i,k,l,y,f,a,sharp_base a s,high⟩

theorem escape_iff_sharp (pn : 0 < n) :
    InjectiveOrbit n ↔ ∀ B, ∃ p u i k l y, B < p ∧ Sharp p u ∧
      Return p u (orbit shortcut i n) k l y ∧ Base (track (orbit shortcut i n) k) p u := by
  constructor
  · intro inj B
    obtain ⟨Q,h⟩ := all_sharp pn inj B
    obtain ⟨p,u,lt,s⟩ := sharp_unbounded (B+Q)
    obtain ⟨i,k,l,y,_,a,b,_⟩ := h p u (by omega) s
    exact ⟨p,u,i,k,l,y,by omega,s,a,b⟩
  · intro many
    apply (Markers.escape_iff pn).mpr
    intro B
    obtain ⟨p,u,i,k,l,y,lt,s,a,_⟩ := many B
    exact ⟨p,u,i,k,l,y,lt,s.toRecord,a⟩

end
end Separation
end ConjectureLab.Collatz
