module

public import ConjectureLab.CollatzIncrementCommon
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An odd-count deficit drives every ancestor out of finite sets
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open InverseMass Periods

/-- The reference orbit has used k more odd inputs when the two paths meet. -/
def Offset (n k x : ℕ) : Prop := ∃ i t, orbit shortcut i n = orbit shortcut t x ∧
  oddSteps i n = oddSteps t x + k

theorem Offset.unique (inj : InjectiveOrbit n) (p : Offset n k x) (q : Offset n h x) :
    k = h := by
  obtain ⟨i,t,a,b⟩ := p
  obtain ⟨j,s,c,e⟩ := q
  have f : i+s = j+t := inj (by
    change orbit shortcut (i+s) n = orbit shortcut (j+t) n
    rw [shortcut_orbit_add i,shortcut_orbit_add j,a,c,← shortcut_orbit_add,
      ← shortcut_orbit_add,add_comm t])
  have r := congrArg (fun u => oddSteps u n) f
  change oddSteps (i+s) n = oddSteps (j+t) n at r
  rw [oddSteps_add i,oddSteps_add j,a,c,b,e] at r
  have z := congrArg (fun u => oddSteps u x) (add_comm t s)
  change oddSteps (t+s) x = oddSteps (s+t) x at z
  rw [oddSteps_add t,oddSteps_add s] at z
  omega

theorem Offset.tail (p : Offset n k x) (j : ℕ) :
    Offset n (k+oddSteps j x) (orbit shortcut j x) := by
  obtain ⟨i,t,a,b⟩ := p
  refine ⟨i+j,t,?_,?_⟩
  · rw [shortcut_orbit_add i,a,← shortcut_orbit_add,← shortcut_orbit_add,add_comm t]
  have z : oddSteps (t+j) x = oddSteps (j+t) x := by rw [add_comm t]
  rw [oddSteps_add t,oddSteps_add j] at z
  rw [oddSteps_add i,a,b]
  omega

theorem Offset.injective (p : Offset n k x) (inj : InjectiveOrbit n) :
    InjectiveOrbit x := by
  obtain ⟨i,t,a,_⟩ := p
  have b := inj.tail i
  rw [a] at b
  intro u v e
  apply b
  change orbit shortcut u x = orbit shortcut v x at e
  change orbit shortcut u (orbit shortcut t x) = orbit shortcut v (orbit shortcut t x)
  rw [← shortcut_orbit_add,← shortcut_orbit_add,add_comm t u,add_comm t v,
    shortcut_orbit_add u,shortcut_orbit_add v,e]

theorem offset_floor (a : InjectiveOrbit n) (B : ℕ) :
    ∃ K, ∀ k ≥ K, ∀ x, Offset n k x → ∀ j, B ≤ orbit shortcut j x := by
  induction B with
  | zero => exact ⟨0,fun _ _ _ _ _ => Nat.zero_le _⟩
  | succ B ih =>
    obtain ⟨K,b⟩ := ih
    by_cases h : ∃ i, Offset n i B
    · obtain ⟨i,f⟩ := h
      refine ⟨K+i+1,fun k l x p j => ?_⟩
      have m := b k (by omega) x p j
      by_contra! c
      have g := p.tail j
      rw [show orbit shortcut j x = B by omega] at g
      have := g.unique a f
      omega
    refine ⟨K,fun k l x p j => ?_⟩
    have m := b k l x p j
    by_contra! c
    exact h ⟨_,by rw [← show orbit shortcut j x = B by omega]; exact p.tail j⟩

end
end ConjectureLab.Collatz.Increments
