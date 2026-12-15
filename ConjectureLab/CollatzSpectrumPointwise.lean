module

public import ConjectureLab.CollatzSpectrumMargin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distinguishing a visit, a nontrivial cycle and an escaping orbit
-/

@[expose] public section
namespace ConjectureLab.Collatz.Spectrum

open Finset Filter Partners Frontier Savings
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


abbrev outer (n : ℕ) := n+n/5

theorem miss_jump (pn : 0 < n) (m : ¬ReachesOne step n) (C : ℕ) :
    ∀ᶠ k in atTop, C*(k+1)^1720599*(count n n k+1) < count n (outer n) k :=
  overwhelms pn (verified_floor.extend pn m (d := 1720600) (by decide)
    (margin (verified_floor n pn m) le_rfl)) (by decide) C

theorem miss_irregular (pn : 0 < n) (m : ¬ReachesOne step n) :
    ∀ᶠ k in atTop, ¬regular n (outer n) k :=
  irregular pn (verified_floor.extend pn m (by decide)
    (margin (verified_floor n pn m) (by decide)))

theorem pointwise (pn : 0 < n) :
    ReachesOne step n ↔ Often n (outer n) := by
  refine ⟨fun r => often_of_eventual (regular_of_visit pn r (by unfold outer; omega)),?_⟩
  intro a
  by_contra m
  exact not_often (miss_irregular pn m) a

theorem stable_answer (pn : 0 < n) :
    ∀ᶠ k in atTop, regular n (outer n) k ↔ ReachesOne step n := by
  by_cases a : ReachesOne step n
  · filter_upwards [regular_of_visit pn a (B := outer n) (by unfold outer; omega)] with k b
    exact iff_of_true b a
  filter_upwards [miss_irregular pn a] with k b
  exact iff_of_false b a

theorem escape_cut (pn : 0 < n) (inj : InjectiveOrbit n) : ¬ Below n (2*n) := by
  rintro ⟨j,h⟩
  obtain ⟨t,rfl⟩ := odd_clock pn j
  have v := transient_square (t := t) pn (by
    rintro i _ ⟨p,a,e⟩
    exact (repeated_iff_cycle n).mpr ⟨i,p,a,e⟩ inj)
  rw [restore,mul_assoc] at h
  nlinarith only [v,Nat.pow_le_pow_left h.le 2]

theorem repeat_iff (pn : 0 < n) :
    ¬InjectiveOrbit n ↔ ∃ D, OrderAtMost (count n (2*n)) D := by
  rw [polynomial_iff pn]
  exact ⟨fun r => crosses pn r _,fun b inj => escape_cut pn inj b⟩

theorem escape_count (pn : 0 < n) (inj : InjectiveOrbit n) (k : ℕ) :
    2^(k/5) ≤ count n (2*n) k := (exponential pn (escape_cut pn inj) k).1

end
end ConjectureLab.Collatz.Spectrum
