module

public import ConjectureLab.CollatzMarkerAntichain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Combining the two-sided band with the floor gap

A return stays above its true minimum on the entire closed lap.
Whenever the band forces that minimum into the interval from 3 to
511, the labels in the finite boundary table are compulsory.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Markers
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier

variable {A : ℕ → Prop} {X : ℕ → ℕ} {x m k i p u l y : ℕ}

theorem Lap.path (a : Lap X p u) (alive : ∀ j ≤ p, A (X j)) :
    Passage A (X 0) p u 0 (X 0) := by
  have h (j : ℕ) (le : j ≤ p) : Passage A (X 0) j (weight X j) 0 (X j) := by
    induction j with
    | zero => simpa [weight] using Passage.start (A := A) (x := X 0) (alive _ (by omega))
    | succ j ih =>
      rw [weight_next]
      exact .binary (ih (by omega)) (a.edge _ le) (alive _ le)
  have e := h p le_rfl
  rwa [a.loop,a.total] at e

theorem Bottom.floor (h : Bottom x k m i) (r : Return p u x k l y)
    (j : ℕ) (le : j ≤ p) : m ≤ track x k j := by
  rcases lt_or_ge j k with lt | ge
  · rw [track_first x k lt.le]
    exact h.least j lt.le
  · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le ge
    rw [track_last,r.segment.1]
    refine h.initial.trans ?_
    rw [← r.head]
    exact Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by have := r.length; omega))
      (Nat.two_pow_pos _)

theorem Return.small (r : Return p u x k l y) (lo : 3^u < 2^p)
    (size : ∀ m : ℕ, Band p u m → 3 ≤ m ∧ m < 512) :
    x ∈ keys ∧ 17*p = 27*u := by
  obtain ⟨m,i,h⟩ := r.bottom
  obtain ⟨min,cap⟩ := size m (h.band r lo)
  have f : Passage (fun z => 3 ≤ z) x p u 0 x := by
    have t := r.lap.path (A := fun z => 3 ≤ z) (fun j hj => min.trans (h.floor r j hj))
    rw [track_first _ _ (Nat.zero_le _)] at t
    exact t
  have pos : 0 < p := by have := r.length; have := r.tail; omega
  have live := f.closed_live (by omega)
  by_cases key : x ∈ keys
  · exact ⟨key,by simpa using (gap_iff f pos).2.mp key⟩
  · have e := live.outside key
    have high := e.closed_live (by omega)
    have partialPath : Passage (fun z => 3 ≤ z) m (p-i) (u-oddSteps i x) 0 x := by
      have hh (j : ℕ) (le : i+j ≤ p) : ∃ d, weight (track x k) i + d = weight (track x k) (i+j) ∧
          Passage (fun z => 3 ≤ z) m j d 0 (track x k (i+j)) := by
        induction j with
        | zero =>
          rw [Nat.add_zero,track_first _ _ h.index.le,h.value]
          exact ⟨0,rfl,.start min⟩
        | succ j ih =>
          obtain ⟨d,num,path⟩ := ih (by omega)
          rw [← Nat.add_assoc,weight_next]
          exact ⟨_,by rw [← Nat.add_assoc,num],
            .binary path (track_steps _ _ _) (min.trans (h.floor r _ le))⟩
      have ip : i ≤ p := by have := h.index; have := r.length; omega
      obtain ⟨d,num,path⟩ := hh (p-i) (by omega)
      rw [Nat.add_sub_of_le ip,r.lap.total,track_weight,min_eq_left h.index.le] at num
      rw [Nat.add_sub_of_le ip,r.lap.loop,track_first _ _ (Nat.zero_le _)] at path
      rw [show u-oddSteps i x=d by omega]
      exact path
    have atM := (partialPath.prefix_live live.tail).outside key
    have jump := (atM.prefix_live high.tail).head.jump
    omega


end
end Markers
end ConjectureLab.Collatz
