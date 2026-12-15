module

public import ConjectureLab.CollatzRoutePredecessors
public import ConjectureLab.CollatzFirstFromAbove
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The inverse path is a first arrival in ordinary time
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Partners Positions Fusion

variable {d r s z u X L D B T : ℕ}

def Higher (t d x z : ℕ) :=
  Path t d x z ∧ ∀ i < t, z < orbit shortcut i x

theorem Higher.first (a : Higher t d x z) : Fusion.First t d x z := by
  refine ⟨a.1,?_,?_⟩
  · rw [← a.1.2,Periods.expand,a.1.1]
  rw [← a.1.2]
  exact expand_above a.2

theorem Higher.start (a : Higher t d x z) : z ≤ x := by
  by_cases p : 0 < t
  · exact (a.2 0 p).le
  have q := a.1.1
  rw [show t = 0 by omega] at q
  exact q.ge

theorem Higher.prepend (a : Higher t d x z) (p : Path k j y x)
    (h : ∀ i < k, z < orbit shortcut i y) : Higher (k+t) (j+d) y z := by
  refine ⟨p.join a.1,?_⟩
  intro i hi
  rcases lt_or_ge i k with l|l
  · exact h i l
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [shortcut_orbit_add,p.1]
  exact a.2 s (by omega)

theorem Higher.join (p : Higher k j y x) (a : Higher t d x z) :
    Higher (k+t) (j+d) y z :=
  a.prepend p.1 (fun i l => lt_of_le_of_lt a.start (p.2 i l))

theorem one_edge (l : 0 < k) (h : z < x) (e : 3*x+1 = 2^k*z) :
    Higher k 1 x z ∧ x%2=1 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  rw [pow_succ',mul_assoc] at e
  have o : x%2=1 := by omega
  have p : Path 1 1 x (2^s*z) := by simp [Partners.Path,orbit,shortcut,oddSteps,o,e]
  refine ⟨⟨by simpa only [Nat.one_add,Nat.add_zero] using p.join (halves s z),?_⟩,o⟩
  intro i hi
  cases i with
  | zero => exact h
  | succ i =>
    have g : shortcut x = 2^s*z := p.1
    rw [orbit,g]
    exact down_to (by by_contra! u; rw [show z=0 by omega] at e; simp at e) (by omega)

theorem Inverse.higher (h : Inverse t d y z) : Higher t d y z := by
  induction h with
  | root => exact ⟨⟨rfl,rfl⟩,by intro i hi; omega⟩
  | add _ l _ h e ih => exact ih.join (one_edge (by omega) h e).1

theorem Inverse.first (h : Inverse t d y z) : Fusion.First t d y z := h.higher.first

theorem Inverse.odd (h : Inverse t d y z) (p : 0 < d) : y%2=1 := by
  induction h with
  | root => contradiction
  | @add v y z k d e h l _ inc eq ih =>
    cases d with
    | zero =>
      cases h
      exact (one_edge (by omega) inc eq).2
    | succ => exact ih (by omega)

end
end ConjectureLab.Collatz.Route
