module

public import ConjectureLab.CollatzWheelSharp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Counting visits up to any real threshold

The rank test is exact on the right-closed intervals used here.
A common set of errors controls the counts for all cuts, including
those where the first or the last visit is absent.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace RecordWheel
open Finset

noncomputable section

open Choices Cuts Partners Savings Markers Separation Tally Transitions Itinerary ReturnRotation


variable {X T : ℕ → ℕ} {p u n w i j : ℕ} {r : ℝ}

noncomputable def cutSet (X T : ℕ → ℕ) (n : ℕ) (r : ℝ) :=
  (range n).filter (fun i => reading X T i ≤ r)

def cut (X T : ℕ → ℕ) (n : ℕ) (r : ℝ) := (cutSet X T n r).card

theorem include_cut : i ∈ cutSet X T n r ↔ i < n ∧ reading X T i ≤ r := by
  simp [cutSet]

theorem Listing.rank_test (l : Listing X p u n w T) (hi : i < n) :
    reading X T i ≤ r ↔ slot n w i < cut X T n r := by
  let s := cutSet X T n r
  let f := slot n w
  have member {j : ℕ} (m : j ∈ s) : j<n ∧ reading X T j ≤ r := include_cut.mp m
  constructor
  · intro le
    have sub : range (slot n w i+1) ⊆ s.image f := by
      intro a m
      have u := mem_range.mp m
      obtain ⟨j,v,h⟩ := l.full ((Nat.le_of_lt_succ u).trans_lt (slot_lt l.rules.pos _ _))
      have b : reading X T j ≤ reading X T i := by
        apply le_of_not_gt
        intro q
        have z := (l.order_iff hi v).mp q
        omega
      exact mem_image.mpr ⟨j,include_cut.mpr ⟨v,b.trans le⟩,h⟩
    have e := (card_le_card sub).trans card_image_le
    rw [card_range] at e
    exact e
  · contrapose!
    intro lt
    have sub : s.image f ⊆ range (slot n w i) := by
      intro a m
      obtain ⟨j,u,rfl⟩ := mem_image.mp m
      exact mem_range.mpr ((l.order_iff (member u).1 hi).mp ((member u).2.trans_lt lt))
    have inj : Set.InjOn f s := fun _ a _ b e => l.unique (member a).1 (member b).1 e
    have e := card_le_card sub
    rw [card_image_of_injOn inj,card_range] at e
    exact e

theorem cut_le (X T : ℕ → ℕ) (n : ℕ) (r : ℝ) : cut X T n r ≤ n := by
  exact (card_le_card (filter_subset _ _)).trans_eq (card_range _)

theorem Listing.error_gap (l : Listing X p u n w T) (s : Sharp p u) (a : i < n) (b : j < n) :
    error X T n w i - error X T n w j < 1 := by
  rcases lt_trichotomy i j with lt|e|lt
  · linarith only [(abs_lt.mp ((l.variation lt b).trans (l.sharp_size s))).1]
  · rw [e,sub_self]; exact zero_lt_one
  · exact (abs_lt.mp ((l.variation lt a).trans (l.sharp_size s))).2

theorem Listing.error_range (l : Listing X p u n w T) (s : Sharp p u) (a : i < n) :
    -1 < error X T n w i ∧ error X T n w i < 2 := by
  have pn := l.rules.pos
  have nn : (0:ℝ) < n := by positivity
  obtain ⟨j,b,q⟩ := l.full (Nat.sub_lt pn (by decide : 0<1))
  have lo : 0 < error X T n w 0 := by
    have z : 0 < reading X T 0 := (bounds (l.spec 0 pn.le).2.1).1
    rw [error,show slot n w 0=0 by simp [slot],Nat.cast_zero,sub_zero]
    exact mul_pos nn z
  have hi : error X T n w j ≤ 1 := by
    have z : reading X T j ≤ 1 := (bounds (l.spec j b.le).2.1).2
    rw [error,q,Nat.cast_sub pn,Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_left z nn.le]
  constructor
  · linarith only [lo,l.error_gap s pn a]
  · linarith only [hi,l.error_gap s a b]

end
end RecordWheel
end ConjectureLab.Collatz
