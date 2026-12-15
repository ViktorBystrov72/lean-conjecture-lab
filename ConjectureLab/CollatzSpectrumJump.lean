module

public import ConjectureLab.CollatzSpectrumRegular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A local growth criterion using only two finite counts
-/

@[expose] public section
namespace ConjectureLab.Collatz.Spectrum

open Finset Filter Partners Frontier Savings
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


theorem local_upper (pn : 0 < n) :
    ∃ C : ℕ, ∀ k, count n n k+1 ≤ C*(k+1)^degree n := by
  obtain ⟨C,f⟩ := (local_bound pn).order
  refine ⟨C+1,fun k => ?_⟩
  rw [add_mul,one_mul]
  exact Nat.add_le_add (f k) (Nat.pow_pos (by omega))

theorem overwhelms (pn : 0 < n) (v : (row n B (degree n+d)).Nonempty) (e : l < d)
    (C : ℕ) : ∀ᶠ k in atTop, C*(k+1)^l*(count n n k+1) < count n B k := by
  obtain ⟨A,g⟩ := local_upper pn
  obtain ⟨w,h⟩ := v
  filter_upwards [dominates h (D := l+degree n) (by omega) (C*A)] with k u
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (g k)) ?_
  rw [pow_add] at u
  exact lt_of_eq_of_lt (by ring) u

theorem irregular (pn : 0 < n) (v : (row n B (degree n+2)).Nonempty) :
    ∀ᶠ k in atTop, ¬regular n B k := by
  filter_upwards [overwhelms pn v (l := 1) (by decide) 1] with k h
  simpa only [regular,not_le,one_mul,pow_one] using h

/-- A positive observation can be arbitrarily late. No deadline or
constant depending on the input is part of the inequality. -/
def Often (n B : ℕ) : Prop := ∀ N, ∃ k ≥ N, regular n B k

theorem often_of_eventual (h : ∀ᶠ k in atTop, regular n B k) : Often n B :=
  fun N => ((eventually_ge_atTop N).and h).exists

theorem not_often (h : ∀ᶠ k in atTop, ¬regular n B k) : ¬Often n B := by
  obtain ⟨N,f⟩ := eventually_atTop.1 h
  intro a
  obtain ⟨k,l,g⟩ := a N
  exact f k l g

theorem collatz_iff : CollatzConjecture ↔ ∀ n, 5 ≤ n → Often n (n+1) := by
  constructor
  · intro c n h
    exact often_of_eventual (regular_of_visit (by omega) (c n (by omega)) (by omega))
  intro h n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p
    by_contra m
    have g : 5 ≤ n := by
      by_contra! f
      exact m (small_reaches p (by omega))
    have b : Floor n := by
      intro w pw f
      by_contra! l
      exact f (ih w l pw)
    exact not_often (irregular p (at_next b p m)) (h n g)

end
end ConjectureLab.Collatz.Spectrum
