module

public import ConjectureLab.CollatzReturnSlices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Bounded discrepancy for every binary pattern

For fixed length n, sufficiently late on an escaping orbit, the
count in any N consecutive start positions differs from N times
the corresponding interval length by at most 4n.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ReturnRotation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions Itinerary

def occurrences {n : ℕ} (a : Profile n) (N x : ℕ) :=
  ((range N).filter (fun k => actual n (state k x) = a)).card

variable {x n i j : ℕ} {a : Profile n}

theorem Slice.discrepancy (h : Slice n i j) (s : Stable n x) (N : ℕ) :
    |(occurrences (model n (border i)) N x:ℝ)-N*(edge n j-border i)| ≤ 4*n := by
  have e : (occurrences (model n (border i)) N x:ℝ) =
      (∑ k ∈ range N, thresholdAt n i (state k x)) -
      (∑ k ∈ range N, thresholdAt n j (state k x)) := by
    rw [← sum_sub_distrib]
    have g := sum_congr (s₁ := range N) (s₂ := range N) rfl
      (fun k _ => h.indicator (s k).1)
    rw [← g,← sum_filter]
    simp [occurrences]
  have l := s.edge_bound (j := i) (h.first.trans (Nat.le_succ n)) N
  have u := s.edge_bound h.last N
  rw [edge,ite_eq_left h.first] at l
  rw [abs_le] at l u ⊢
  constructor <;> linarith only [l.1,l.2,u.1,u.2,e]

theorem frequency (p : a ∈ binary n) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x, Stable n x → ∀ N : ℕ,
      |(occurrences a N x:ℝ)-N*ρ| ≤ 4*n := by
  rw [binary_set] at p
  obtain ⟨i,l,rfl⟩ := mem_image.mp p
  obtain ⟨j,h⟩ := next_edge (Nat.le_of_lt_succ (mem_range.mp l))
  exact ⟨_,sub_pos.mpr h.ordered,fun _ => h.discrepancy⟩

theorem Marked.uniform_frequencies (m : Marked x) (inj : InjectiveOrbit x) (n : ℕ) :
    ∃ J, ∀ a ∈ binary n, ∃ ρ : ℝ, 0 < ρ ∧ ∀ j ≥ J, ∀ N : ℕ,
      |(occurrences a N (state j x):ℝ)-N*ρ| ≤ 4*n := by
  obtain ⟨J,s⟩ := m.stable inj n
  refine ⟨J,fun a p => ?_⟩
  obtain ⟨ρ,r,f⟩ := frequency p
  exact ⟨ρ,r,fun j l => f _ (s j l)⟩


end
end ReturnRotation
end ConjectureLab.Collatz
