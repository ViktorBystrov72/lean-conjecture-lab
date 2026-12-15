module

public import ConjectureLab.CollatzProfileOrigin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Aligning two forward paths at a prescribed signed difference of odd counts
-/

@[expose] public section
namespace ConjectureLab.Collatz.Profiles

open Finset Filter Partners Frontier Savings Spectrum DyadicMin Increments InverseMass Periods
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

variable {c e : ℤ}

/-- A meeting with c extra odd inputs on the path from x. -/
def Aligned (n : ℕ) (c : ℤ) (x : ℕ) : Prop :=
  ∃ i t, orbit shortcut t x = orbit shortcut i n ∧
    (oddSteps t x : ℤ) = (oddSteps i n : ℤ) + c

theorem aligned_shift (a : orbit shortcut t x = orbit shortcut i n)
    (f : (oddSteps t x : ℤ) = (oddSteps i n : ℤ) + c) (j : ℕ) :
    orbit shortcut (t+j) x = orbit shortcut (i+j) n ∧
      (oddSteps (t+j) x : ℤ) = (oddSteps (i+j) n : ℤ) + c := by
  rw [shortcut_orbit_add t,shortcut_orbit_add i,oddSteps_add t,oddSteps_add i,a]
  exact ⟨rfl,by omega⟩

theorem Aligned.late (h : Aligned n c x) :
    ∀ᶠ i in atTop, ∃ t, orbit shortcut t x = orbit shortcut i n ∧
      (oddSteps t x : ℤ) = (oddSteps i n : ℤ) + c := by
  obtain ⟨i,t,a,f⟩ := h
  filter_upwards [eventually_ge_atTop i] with j l
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  exact ⟨_,aligned_shift a f r⟩

theorem Aligned.injective (h : Aligned n c x) (a : InjectiveOrbit n) :
    InjectiveOrbit x := by
  obtain ⟨i,t,p,_⟩ := h
  have b := a.tail i
  rw [← p] at b
  intro u v e
  apply b
  change orbit shortcut u x = orbit shortcut v x at e
  change orbit shortcut u (orbit shortcut t x) = orbit shortcut v (orbit shortcut t x)
  rw [← shortcut_orbit_add,← shortcut_orbit_add,add_comm t u,add_comm t v,
    shortcut_orbit_add u,shortcut_orbit_add v,e]

theorem Aligned.unique (a : InjectiveOrbit n) (h : Aligned n c x) (g : Aligned n e x) :
    c = e := by
  obtain ⟨_,⟨i,p,r⟩,j,q,s⟩ := (h.late.and g.late).exists
  obtain rfl : i = j := h.injective a (p.trans q.symm)
  omega

theorem Aligned.summit (p : 0 < n) (q : 0 < x) (h : Aligned n c x) :
    summit x = summit n := by
  obtain ⟨i,t,e,_⟩ := h
  rw [← summit_tail q t,e,summit_tail p i]

end
end ConjectureLab.Collatz.Profiles
