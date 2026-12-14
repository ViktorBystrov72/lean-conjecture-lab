module

public import ConjectureLab.CollatzItineraryGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Nine new left endpoints at every length

Pull back the previous endpoints and add the nine initial ones.
The two sets stay disjoint on every step, by the denominator test.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Itinerary
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions

def starts : Finset ℚ := words.toFinset.image Nat.cast

def cuts : ℕ → Finset ℚ
  | 0 => ∅
  | n+1 => starts ∪ (cuts n).image undo

variable {a b n : ℕ} {x : ℚ} {e : Entry}

theorem mem_starts : x ∈ starts ↔ ∃ c ∈ words, (c : ℚ) = x := by
  simp [starts]

theorem starts_card : starts.card = 9 := by decide +kernel

theorem starts_in (h : x ∈ starts) : Domain x := by
  obtain ⟨c,m,rfl⟩ := mem_starts.mp h
  exact ⟨c,m,le_rfl,by linarith⟩

theorem cuts_one : cuts 1 = starts := by simp [cuts]

theorem starts_sub (n : ℕ) : starts ⊆ cuts (n+1) := by
  rw [cuts]
  exact subset_union_left

theorem mem_cuts (h : x ∈ cuts n) : Domain x ∧ Grid (24*n) x := by
  induction n generalizing x with
  | zero => simp [cuts] at h
  | succ n ih =>
    rw [cuts,mem_union] at h
    rcases h with m|m
    · refine ⟨starts_in m,?_⟩
      obtain ⟨c,_,rfl⟩ := mem_starts.mp m
      exact grid_nat _ _
    · obtain ⟨y,v,rfl⟩ := mem_image.mp m
      obtain ⟨u,g⟩ := ih v
      refine ⟨u.undo_mem,(g.pull _).extend ?_⟩
      have := (exponents _ (tile_backward.picked u).1).2.2
      omega

theorem cuts_disjoint (n : ℕ) : Disjoint starts ((cuts n).image undo) := by
  apply disjoint_left.mpr
  intro x a b
  obtain ⟨y,v,rfl⟩ := mem_image.mp b
  obtain ⟨c,m,e⟩ := mem_starts.mp a
  obtain ⟨u,g⟩ := mem_cuts v
  obtain ⟨p,l⟩ := small_words c m
  exact g.avoids (tile_backward.picked u).1 p (Nat.lt_of_succ_lt l) e.symm

theorem cuts_card (n : ℕ) : (cuts n).card = 9*n := by
  induction n with
  | zero => simp [cuts]
  | succ n ih =>
    have inj : Set.InjOn undo ↑(cuts n) := by
      intro x u y v e
      have h := congrArg move e
      rwa [move_undo (mem_cuts u).1,move_undo (mem_cuts v).1] at h
    rw [cuts,card_union_of_disjoint (cuts_disjoint n),card_image_of_injOn inj,
      ih,starts_card]
    omega

theorem left_cut (m : e ∈ entries) (n : ℕ) : left e ∈ cuts (n+2) := by
  rcases le_total (e.1 : ℚ) ((e.2.1 : ℚ) / scale e) with l|l
  · have a : move (left e) = (e.2.1 : ℚ) := by
      rw [(left_inside m).move_eq,left,max_eq_right l,mul_div_cancel₀ _ (scale_pos e).ne']
    have q : move (left e) ∈ starts :=
      mem_starts.mpr ⟨_,(tile_backward.1 _ m).1,a.symm⟩
    rw [cuts]
    exact mem_union_right _ (mem_image.mpr
      ⟨_,starts_sub n q,undo_move (left_domain m)⟩)
  · exact starts_sub _ (mem_starts.mpr
      ⟨_,(tile_forward.1 _ m).1,(max_eq_left l).symm⟩)


end
end Itinerary
end ConjectureLab.Collatz
