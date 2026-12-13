module

public import ConjectureLab.CollatzReturnWidths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Polynomial windows for all binary patterns

Use the lower bound for each interval length with the common
frequency discrepancy. The origin of the late tail may depend on
both the orbit and the desired length.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ReturnRotation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions Itinerary

def Wide (n N : ℕ) : Prop :=
  4*n*(46*n)^15 ≤ N ∨ (n ≤ 2^2043 ∧ (4*n)^2*(46*n)^3 ≤ N^2)

variable {n x N : ℕ} {ρ : ℝ} {a : Profile n}

theorem Wide.enough (w : Wide n N) (pn : 0 < n) (pr : 0 < ρ) (s : Spaced n ρ) :
    4*(n:ℝ) < N*ρ := by
  have p : 0 < 4*(n:ℝ) := by positivity
  rcases w with l|⟨r,l⟩
  · have l' : 4*(n:ℝ)*(46*n)^15 ≤ N := by exact_mod_cast l
    have a := mul_le_mul_of_nonneg_right l' pr.le
    rw [mul_assoc] at a
    exact (lt_mul_of_one_lt_right p s.1).trans_le a
  · have l' : (4*(n:ℝ))^2*(46*n)^3 ≤ (N:ℝ)^2 := by exact_mod_cast l
    have lt : (4*(n:ℝ))^2 < ((N:ℝ)*ρ)^2 := by
      rw [mul_pow (N:ℝ)]
      have a := mul_le_mul_of_nonneg_right l' (sq_nonneg ρ)
      rw [mul_assoc] at a
      exact (lt_mul_of_one_lt_right (by positivity) (s.2 r)).trans_le a
    exact lt_of_not_ge (fun le => lt.not_ge (pow_le_pow_left₀ (by positivity) le 2))

theorem Stable.sees (s : Stable n x) (pn : 0 < n) (w : Wide n N) (m : a ∈ binary n) :
    ∃ k < N, actual n (state k x) = a := by
  obtain ⟨ρ,p,g,h⟩ := frequency_lower m pn
  have q := (abs_le.mp (h x s N)).1
  have b := w.enough pn p g
  have l : 0 < occurrences a N x := by
    exact_mod_cast (show (0:ℝ) < occurrences a N x by linarith)
  obtain ⟨k,v⟩ := Finset.card_pos.mp l
  obtain ⟨lt,e⟩ := mem_filter.mp v
  exact ⟨k,mem_range.mp lt,e⟩

theorem Marked.all_profiles (m : Marked x) (inj : InjectiveOrbit x) (pn : 0 < n) :
    ∃ J, ∀ j ≥ J, ∀ N, Wide n N →
      (range N).image (fun k => actual n (state (j+k) x)) = binary n := by
  obtain ⟨J,h⟩ := m.stable inj n
  refine ⟨J,fun j l N w => ?_⟩
  ext a
  constructor
  · intro p
    obtain ⟨k,_,rfl⟩ := mem_image.mp p
    rw [state_add]
    exact (h j l k).1
  · intro p
    obtain ⟨k,b,e⟩ := (h j l).sees pn w p
    exact mem_image.mpr ⟨k,mem_range.mpr b,by rw [state_add]; exact e⟩


end
end ReturnRotation
end ConjectureLab.Collatz
