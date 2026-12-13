module

public import ConjectureLab.CollatzItineraryEscape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Two permitted rows that cannot follow one another

The positive affine correction already rules out the triple
891, 95, 243 at the original floor 8192.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Itinerary
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions

variable {x a c d : ℕ} {v : List ℕ} {t h : ℕ}

theorem Chain.advance (g : Chain x a c (d::v)) (m : (c,d,t,h) ∈ entries)
    (q : ℚ) (p : 3^a*q ≤ (x:ℚ)) :
    ∃ b, Chain (path x t) b d v ∧
      3^b*(scale (c,d,t,h)*q) ≤ (path x t : ℚ) := by
  cases g with
  | @extend x a b u i j w hop rest =>
    have tie := (hop.difference (by decide)).1
    rw [path_weight] at tie
    have eq := deterministic _ hop.true_graph _ m rfl rfl
    have s := (transport (e := entry i j u) hop.true_graph tie 0).1
    have l := s (scale (entry i j u)*q) (by rw [mul_div_cancel_left₀ _ (scale_pos _).ne']; exact p)
    have ht : u=t := congrArg (·.2.2.1) eq
    rw [eq] at l
    rw [ht] at rest
    exact ⟨b,rest,l⟩

theorem forbidden_891 (x a : ℕ) : ¬Reads x a [891,95,243] := by
  rintro ⟨c,w,h,g⟩
  obtain ⟨rfl,rfl⟩ := List.cons.inj h
  have p : 3^a*(891:ℚ) ≤ (x:ℚ) := by exact_mod_cast (cylinder_bounds g.first.2.2).1
  obtain ⟨b,s,l⟩ := g.advance (t := 27) (h := 15) (by decide +kernel) _ p
  obtain ⟨d,r,k⟩ := s.advance (t := 24) (h := 16) (by decide +kernel) _ l
  have u := (head_bounds.mp r.first.2.2).2
  have num : (243:ℚ)+1 ≤ scale (95,243,24,16)*(scale (891,95,27,15)*891) := by
    decide +kernel
  exact u.not_ge ((mul_le_mul_of_nonneg_left num (by positivity)).trans k)


end
end Itinerary
end ConjectureLab.Collatz
