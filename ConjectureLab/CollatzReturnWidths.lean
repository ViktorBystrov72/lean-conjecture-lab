module

public import ConjectureLab.CollatzReturnSpacing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Lower bounds for all profile frequencies

Every internal spacing is a difference of two rotation thresholds.
The final interval uses the distance to the previous integer.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ReturnRotation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions Itinerary

variable {i j n : ℕ} {a : Profile n}

theorem upper_le (i : ℕ) : upper i ≤ i :=
  Nat.ceil_le.mpr (mul_le_of_le_one_right (by positivity) angle_lt.le)

theorem ordered_gap (hi : i < j) (hj : j ≤ n) : Spaced n |border j-border i| := by
  have l : upper i ≤ upper j :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) angle_pos.le)
  have h := spaced_form (Nat.sub_pos_of_lt hi) ((Nat.sub_le _ _).trans hj)
    ((Nat.sub_le (upper j) (upper i)).trans ((upper_le _).trans hj))
  rw [Nat.cast_sub hi.le,Nat.cast_sub l] at h
  have e : border j-border i = -(((j:ℝ)-i)*angle-((upper j:ℝ)-upper i)) := by
    unfold border
    ring
  rwa [e,abs_neg]

theorem Slice.spacing (h : Slice n i j) (pn : 0 < n) : Spaced n (edge n j-border i) := by
  have lt := h.ordered
  by_cases l : j ≤ n
  · rw [edge,ite_eq_left l] at lt ⊢
    rw [← abs_of_pos (sub_pos.mpr lt)]
    rcases lt_trichotomy i j with a|a|a
    · exact ordered_gap a l
    · exact (lt.ne (congrArg border a)).elim
    · rw [abs_sub_comm]
      exact ordered_gap a h.first
  · rw [edge,ite_eq_right l] at lt ⊢
    have p : 0 < i := by
      by_contra! bad
      have eq := Nat.eq_zero_of_le_zero bad
      have a : border i < border 1 := by
        rw [eq,border_zero]
        exact lt_of_le_of_ne (border_mem 1).1 (by rw [← border_zero]; exact borders_distinct (by decide))
      have b := h.next 1 pn a
      rw [edge,ite_eq_right l] at b
      exact (border_mem 1).2.not_ge b
    have u : 1 ≤ upper i := Nat.one_le_ceil_iff.mpr (mul_pos (by positivity) angle_pos)
    have g := spaced_form p h.first ((Nat.sub_le (upper i) 1).trans ((upper_le i).trans h.first))
    have e : (i:ℝ)*angle-((upper i-1:ℕ):ℝ) = 1-border i := by
      rw [Nat.cast_sub u,Nat.cast_one,border]
      ring
    rwa [e,abs_of_pos (sub_pos.mpr lt)] at g

theorem frequency_lower (p : a ∈ binary n) (pn : 0 < n) :
    ∃ ρ : ℝ, 0 < ρ ∧ Spaced n ρ ∧ ∀ x, Stable n x → ∀ N : ℕ,
      |(occurrences a N x:ℝ)-N*ρ| ≤ 4*n := by
  rw [binary_set] at p
  obtain ⟨i,l,rfl⟩ := mem_image.mp p
  obtain ⟨j,h⟩ := next_edge (Nat.le_of_lt_succ (mem_range.mp l))
  exact ⟨_,sub_pos.mpr h.ordered,h.spacing pn,fun _ => h.discrepancy⟩


end
end ReturnRotation
end ConjectureLab.Collatz
