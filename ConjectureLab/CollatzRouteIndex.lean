module

public import ConjectureLab.CollatzRouteStopping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One carry word and one unspent valuation specify at most one starting index
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

def admissible (n x : ℕ) (v : List Bool) (i j : ℕ) (e : List ℤ) : Prop :=
  j+v.length ≤ n ∧ ∃ u ∈ flips j, width u+i = height n x ∧
    digits (n-j) (ancestor n x u) v = e

theorem witness {e : List ℤ} (a : admissible n x v i j e) :
    j ≤ height n x ∧ ∃ y, (2:ℤ)^(height n x-i)*rep (n-j) y = rep n x ∧
      digits (n-j) y v = e := by
  obtain ⟨l,u,hu,r,f⟩ := a
  have b := (width_bounds u).1
  have q := mem_flips.mp hu
  refine ⟨by omega,ancestor n x u,?_,f⟩
  rw [show height n x-i = width u by omega,← q]
  exact (no_wrap (by omega) (by omega)).2

theorem unique_index {e : List ℤ} (g : x ∈ active b n) (s : i < 164)
    (l : v.length = readout (height n x))
    (a : admissible n x v i j e) (c : admissible n x v i k e) : j = k := by
  obtain ⟨p,u,hu,fu⟩ := witness a
  obtain ⟨q,y,hy,fy⟩ := witness c
  exact distinguish g p q a.1 c.1 l (by omega) hu hy (fu.trans fy.symm)

variable {z : ℝ}

def ticket (n x : ℕ) (z : ℝ) (v : List Bool) (j i : ℕ) (e : List ℤ)
    (u : List Bool) : ℝ :=
  if admissible n x v i j e then
    (if width u+i = height n x then (1:ℝ) else 0)*z^marks e
  else 0

theorem ticket_nonneg (hz : 0 ≤ z) (n x : ℕ) (v : List Bool) (j i : ℕ) (e : List ℤ)
    (u : List Bool) : 0 ≤ ticket n x z v j i e u := by
  unfold ticket
  split_ifs <;> positivity

theorem ticket_sum (g : x ∈ active b n) (hz : 0 ≤ z) (s : i < 164)
    (l : v.length = readout (height n x)) (J : Finset ℕ) (e : List ℤ) :
    (∑ j ∈ J, 𝔼 u ∈ flips j, ticket n x z v j i e u) ≤
      (256*(3/4:ℝ)^readout (height n x))*z^marks e := by
  by_cases r : ∃ j ∈ J, admissible n x v i j e
  · obtain ⟨j,hj,a⟩ := r
    rw [sum_eq_single_of_mem j hj]
    · simp only [ticket,a,↓reduceIte,← expect_mul]
      exact mul_le_mul_of_nonneg_right (width_atom _ _ _ s) (by positivity)
    intro k _ ne
    have b : ¬admissible n x v i k e := fun h => ne (unique_index g s l h a)
    simp only [ticket,b,↓reduceIte,expect_const_zero]
  push Not at r
  rw [sum_eq_zero]
  · positivity
  intro j hj
  simp only [ticket,r j hj,↓reduceIte,expect_const_zero]

end
end ConjectureLab.Collatz.Route
