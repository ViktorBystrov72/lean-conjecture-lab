module

public import ConjectureLab.CollatzReturnAverages
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Counting one binary profile by two thresholds

Include one as a terminal breakpoint. The difference of the
indicators at consecutive breakpoints selects exactly one profile.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ReturnRotation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions Itinerary

def edge (n j : ℕ) : ℝ := if j ≤ n then border j else 1

def thresholdAt (n j x : ℕ) : ℝ := if j ≤ n then vote j x else 0

structure Slice (n i j : ℕ) : Prop where
  first : i ≤ n
  last : j ≤ n+1
  ordered : border i < edge n j
  next : ∀ k ≤ n, border i < border k → edge n j ≤ border k

variable {n i j x : ℕ} {r : ℝ}

theorem next_edge (p : i ≤ n) : ∃ j, Slice n i j := by
  let s := (range (n+2)).filter (fun k => border i < edge n k)
  have a : n+1 ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega),
    by simpa [edge] using (border_mem i).2⟩
  obtain ⟨j,b,h⟩ := exists_min_image s (edge n) ⟨_,a⟩
  obtain ⟨l,t⟩ := mem_filter.mp b
  refine ⟨j,p,Nat.le_of_lt_succ (mem_range.mp l),t,fun k le lt => ?_⟩
  have u : edge n k = border k := ite_eq_left le
  exact (h k (mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [u]⟩)).trans_eq u

theorem Slice.member (h : Slice n i j) (p : 0 ≤ r) (q : r < 1) :
    model n r = model n (border i) ↔ border i ≤ r ∧ r < edge n j := by
  rw [model_eq_iff p q (border_mem _).1 (border_mem _).2]
  constructor
  · intro g
    refine ⟨(g i h.first).mpr le_rfl,?_⟩
    by_contra! big
    have t := h.ordered
    unfold edge at big t
    split at big
    next l => rw [ite_eq_left l] at t; exact t.not_ge ((g j l).mp big)
    next => exact q.not_ge big
  · rintro ⟨l,u⟩ k le
    exact ⟨fun b => le_of_not_gt (fun a => u.not_ge ((h.next k le a).trans b)),
      fun b => b.trans l⟩

theorem thresholdAt_eq (p : 0 ≤ r) (q : r < 1) (e : actual n x = model n r) (j : ℕ) :
    thresholdAt n j x = if edge n j ≤ r then 1 else 0 := by
  unfold thresholdAt edge
  split
  next l =>
    have eq : wraps j x = ⌊j*angle+r⌋₊ := congrFun e ⟨j,Nat.lt_succ_of_le l⟩
    rw [vote,eq]
    exact threshold p q _
  next => simp [q.not_ge]

theorem Slice.indicator (h : Slice n i j) (g : actual n x ∈ binary n) :
    (if actual n x = model n (border i) then (1:ℝ) else 0) =
    thresholdAt n i x - thresholdAt n j x := by
  obtain ⟨r,p,q,e⟩ := profile_model g
  rw [thresholdAt_eq p q e,thresholdAt_eq p q e,e]
  have l : edge n i = border i := ite_eq_left h.first
  rw [l]
  simp only [h.member p q]
  have := h.ordered
  split_ifs <;> first | linarith | grind

theorem Stable.edge_bound (h : Stable n x) (l : j ≤ n+1) (N : ℕ) :
    |(∑ k ∈ range N, thresholdAt n j (state k x))-N*(1-edge n j)| ≤ 2*n := by
  by_cases lt : j ≤ n
  · simp only [edge,thresholdAt,ite_eq_left lt]
    exact (h.vote_bound j N).trans (by gcongr)
  · have eq : j = n+1 := by omega
    simp [edge,thresholdAt,eq]


end
end ReturnRotation
end ConjectureLab.Collatz
