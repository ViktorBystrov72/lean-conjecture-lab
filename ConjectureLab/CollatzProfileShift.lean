module

public import ConjectureLab.CollatzProfileSource
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A signed offset indexes all optimal origins in the component
-/

@[expose] public section
namespace ConjectureLab.Collatz.Profiles

open Finset Filter Partners Frontier Savings Spectrum DyadicMin Increments InverseMass Periods
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

variable {c e : ℤ}

theorem Aligned.trans (h : Aligned n c x) (g : Aligned x e y) :
    Aligned n (c+e) y := by
  obtain ⟨i,t,p,h⟩ := h
  obtain ⟨j,s,q,g⟩ := g
  refine ⟨i+j,s+t,?_,?_⟩
  · rw [shortcut_orbit_add s,q,← shortcut_orbit_add,add_comm j t,shortcut_orbit_add t,p,
      ← shortcut_orbit_add]
  have f := congrArg (fun u => oddSteps u x) (add_comm j t)
  change oddSteps (j+t) x = oddSteps (t+j) x at f
  rw [oddSteps_add j,oddSteps_add t] at f
  rw [oddSteps_add s,oddSteps_add i,q,← p]
  omega

theorem Aligned.symm (h : Aligned n c x) : Aligned x (-c) n := by
  obtain ⟨i,t,p,h⟩ := h
  exact ⟨t,i,p.symm,by omega⟩

theorem Aligned.shift (p : 0 < n) (q : 0 < x) (h : Aligned n c x) (e : ℤ) :
    source x e = source n (c+e) := by
  have s := source_spec q e
  exact Source.unique ⟨s.odd,s.bottom,h.trans s.align⟩ (source_spec p _)

theorem source_tail (p : 0 < n) (i : ℕ) (c : ℤ) :
    source (orbit shortcut i n) c = source n (c-oddSteps i n) := by
  have h : Aligned n (-(oddSteps i n:ℤ)) (orbit shortcut i n) :=
    ⟨i,0,rfl,by simp [oddSteps]⟩
  rw [h.shift p (shortcut_positive p i),sub_eq_add_neg,add_comm c]

def profile (n : ℕ) (c : ℤ) := mark (source n c)

theorem profile_pos (n : ℕ) (c : ℤ) : 0 < profile n c := mark_pos _

theorem profile_lt (p : 0 < n) (a : InjectiveOrbit n) (c : ℤ) : profile n c < 1 :=
  mark_lt (source_spec p c).pos ((source_spec p c).align.injective a)

theorem profile_repeat (p : 0 < n) (a : ¬InjectiveOrbit n) (c : ℤ) :
    profile n c = 1 := by
  have h := source_spec p c
  have f : ¬InjectiveOrbit (source n c) := fun i => a (h.align.symm.injective i)
  rw [profile,mark,survival_balance.zero_of_repeat (by decide) h.pos f,mul_zero,sub_zero]

end
end ConjectureLab.Collatz.Profiles
