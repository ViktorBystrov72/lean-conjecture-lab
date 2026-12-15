module

public import ConjectureLab.CollatzIncrementMaximum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The maximum either decreases to zero or eventually stays constant
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


theorem stable_above (p : 0 < c) :
    ∀ᶠ d in atTop, ∀ x, c ≤ rate d x → rate d x = lasting x := by
  have h := (eventually_all_finset (range (Nat.ceil (1/c)+1))).mpr
    (fun x _ => rate_stable x)
  filter_upwards [h] with d f x l
  exact f _ (restrict p l)

theorem small_iff : CollatzConjecture ↔ ∀ c : ℝ, 0 < c → ∃ d, maximum d < c := by
  constructor
  · intro h c p
    obtain ⟨d,f⟩ := (stable_above p).exists
    obtain ⟨x,_,a,_⟩ := maximum_spec d
    refine ⟨d,lt_of_not_ge fun b => ?_⟩
    have e := f x (b.trans_eq a)
    exact positive_iff.mp ⟨x,(p.trans_le b).trans_eq (a.trans e)⟩ h
  intro s
  by_contra h
  obtain ⟨x,g⟩ := positive_iff.mpr h
  obtain ⟨d,l⟩ := s _ g
  exact l.not_ge ((lasting_le d x).trans (rate_bound d x))

/-- A single nonzero persistent contribution forces the maximum itself
to become constant, with a fixed maximizing source. -/
theorem fixed_winner (h : ¬CollatzConjecture) :
    ∃ x D, 0 < lasting x ∧ ∀ d ≥ D, maximum d = rate d x ∧ rate d x = lasting x := by
  obtain ⟨y,p⟩ := positive_iff.mpr h
  obtain ⟨D,f⟩ := (stable_above p).exists
  obtain ⟨x,_,e,_⟩ := maximum_spec D
  have l := (lasting_le D y).trans (rate_bound D y)
  have a := f x (l.trans_eq e)
  refine ⟨x,D,(p.trans_le l).trans_eq (e.trans a),fun d b => ?_⟩
  have m : maximum d ≤ lasting x := (maximum_steps b).trans_eq (e.trans a)
  exact ⟨le_antisymm (m.trans (lasting_le d x)) (rate_bound d x),
    le_antisymm ((rate_bound d x).trans m) (lasting_le d x)⟩

theorem plateau_iff :
    ¬CollatzConjecture ↔ ∃ D, ∀ d ≥ D, maximum d = maximum D := by
  constructor
  · intro h
    obtain ⟨x,D,_,a⟩ := fixed_winner h
    exact ⟨D,fun d l => ((a d l).1.trans (a d l).2).trans
      ((a D le_rfl).1.trans (a D le_rfl).2).symm⟩
  rintro ⟨D,b⟩ c
  obtain ⟨d,l⟩ := small_iff.mp c _ (maximum_pos D)
  exact l.not_ge ((b (D+d) (by omega)).symm.trans_le (maximum_steps (by omega)))

end
end ConjectureLab.Collatz.Increments
