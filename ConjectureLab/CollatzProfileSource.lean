module

public import ConjectureLab.CollatzProfileAlignment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One odd bottom per integer offset on every positive orbit
-/

@[expose] public section
namespace ConjectureLab.Collatz.Profiles

open Finset Filter Partners Frontier Savings Spectrum DyadicMin Increments InverseMass Periods
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

variable {c e : ℤ}

/-- The odd representative of an offset that minimizes the normalized input. -/
structure Source (n : ℕ) (c : ℤ) (x : ℕ) : Prop where
  odd : ¬2 ∣ x
  bottom : Bottom x
  align : Aligned n c x

theorem Source.pos (h : Source n c x) : 0 < x := by have := h.odd; omega

theorem Source.unique (h : Source n c x) (g : Source n c y) : x = y := by
  obtain ⟨i,⟨t,p,r⟩,s,q,l⟩ := (h.align.late.and g.align.late).exists
  have u := forward h.odd h.bottom
    (show Path t (oddSteps t x) x (orbit shortcut i n) from ⟨p,rfl⟩)
  have v := forward g.odd g.bottom
    (show Path s (oddSteps t x) y (orbit shortcut i n) from ⟨q,by omega⟩)
  exact (u.unique v).2

theorem source_exists (p : 0 < n) (c : ℤ) : ∃ x, Source n c x := by
  obtain ⟨i,b,l,h⟩ := late_base p c.natAbs
  let d := ((oddSteps i n : ℤ) + c).toNat
  have m : b < d := by unfold d; omega
  obtain ⟨x,q⟩ := opt_at (show 0 < d by omega) h.unit
  refine ⟨x,q.odd,h.bottom m q,i,_,q.path.1,?_⟩
  rw [q.path.2]
  unfold d
  omega

def source (n : ℕ) (c : ℤ) : ℕ :=
  if h : 0 < n then (source_exists h c).choose else 0

theorem source_spec (p : 0 < n) (c : ℤ) : Source n c (source n c) := by
  rw [source,dite_eq_left p]
  exact (source_exists p c).choose_spec

theorem source_injective (p : 0 < n) (a : InjectiveOrbit n) :
    Function.Injective (source n) := by
  intro c e h
  have g := (source_spec p c).align
  rw [h] at g
  exact g.unique a (source_spec p e).align

theorem source_self (o : ¬2 ∣ x) (b : Bottom x) : source x 0 = x :=
  (source_spec (by omega : 0 < x) 0).unique ⟨o,b,0,0,rfl,by simp⟩

theorem source_all (p : 0 < n) (o : ¬2 ∣ x) (b : Bottom x) :
    x ∈ Set.range (source n) ↔ ∃ i t, orbit shortcut t x = orbit shortcut i n := by
  constructor
  · rintro ⟨c,rfl⟩
    obtain ⟨i,t,r,_⟩ := (source_spec p c).align
    exact ⟨i,t,r⟩
  rintro ⟨i,t,e⟩
  exact ⟨(oddSteps t x:ℤ)-oddSteps i n,
    (source_spec p _).unique ⟨o,b,i,t,e,by omega⟩⟩

end
end ConjectureLab.Collatz.Profiles
