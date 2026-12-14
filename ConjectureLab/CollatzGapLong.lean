module

public import ConjectureLab.CollatzGapRepeat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Superlinear lower bounds for any uniform meeting deadline
-/

@[expose] public section
namespace ConjectureLab.Collatz.LongGap

open Partners Filter

noncomputable section

open Coalescence

variable {t a h g L d j : ℕ}

/-- A witness that no uniform deadline at or before t can work for budget d. -/
def Apart (d t : ℕ) : Prop :=
  ∃ x, 0 < x ∧ oddSteps t x ≤ d ∧ oddSteps t (x+1) ≤ d ∧ ¬Meet t x (x+1)

theorem Pair.apart (p : Pair t a h g) (v : 0 < h) (l : a+h ≤ d) (r : j ≤ t) :
    Apart d j := by
  obtain ⟨x,z,w,f,q,e,_⟩ := p
  have u := q.2
  have b := e.2
  refine ⟨x,f,(oddSteps_mono r _).trans (u.le.trans l),
    (oddSteps_mono r _).trans (by omega),earlier ?_ r⟩
  exact fun m => by have := m.2; omega

theorem RepeatGap.long (w : RepeatGap L h g) (l : 505*h+j ≤ d) :
    Apart d (L*j) := by
  obtain ⟨t,a,s,p⟩ := w.seed
  exact (w.iterate p j).apart w.positive (by omega) (Nat.le_add_left _ _)

theorem lower (l : 2 ≤ L) (v : 505*2^L+j ≤ d) : Apart d (L*j) := by
  obtain ⟨h,b,g,w⟩ := exists_gap l
  exact w.long (by omega)

/-- The factor multiplying d can be arbitrarily large. -/
theorem superlinear (M : ℕ) :
    ∀ᶠ d : ℕ in atTop, Apart d (M*d) := by
  let L := 2*(M+1)
  let B := 505*2^L
  filter_upwards [eventually_ge_atTop (2*B)] with d l
  have v : 505*2^L+(d-B) ≤ d := by change B+(d-B) ≤ d; omega
  obtain ⟨x,p,u,r,q⟩ := lower (by unfold L; omega : 2 ≤ L) v
  have f : M*d ≤ L*(d-B) := by
    calc
      _ ≤ (M+1)*(2*(d-B)) := Nat.mul_le_mul (Nat.le_succ _) (by omega)
      _ = _ := by unfold L; ring
  exact ⟨x,p,(oddSteps_mono f _).trans u,(oddSteps_mono f _).trans r,earlier q f⟩

end
end ConjectureLab.Collatz.LongGap
