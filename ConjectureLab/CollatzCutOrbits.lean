module

public import ConjectureLab.CollatzCutLimit
public import ConjectureLab.CollatzHeads
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Boundary circuits required by the ordinary problem

An orbit missing one would give a boundary circuit in the open
range above 63/100. An escaping orbit would require such circuits
with arbitrarily large lower bounds and periods. The circuits may
use odd deletions that the ordinary Collatz orbit cannot take.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Cuts
open Finset

noncomputable section

open Choices

variable {m n i a c : ℕ}

theorem future_live (high : ∀ j ≥ i, m ≤ orbit shortcut j n) :
    Live m (orbit shortcut i n) := by
  let X := fun k => orbit shortcut (i+k) n
  have step (k : ℕ) : Move (X k) (X (k+1)) := by
    unfold X
    rw [← Nat.add_assoc,shortcut_orbit_add (i+k)]
    exact .inl (shortcut_allowed _)
  exact live_of_run (X := X) (fun k => high _ (by omega)) step 0

theorem miss_live (pn : 0 < n) (miss : ¬ReachesOne step n) (i : ℕ) :
    Live 48 (orbit shortcut i n) := by
  have bad (j : ℕ) : ¬ReachesOne step (orbit shortcut j n) :=
    fun hit => miss (reachesOne_of_shortcut_meeting (k := j) (l := 0) rfl hit)
  have high (j : ℕ) : 3 ≤ orbit shortcut j n := by
    have p := shortcut_positive pn j
    by_contra! lt
    rcases (show orbit shortcut j n = 1 ∨ orbit shortcut j n = 2 by omega) with e | e
    · exact bad j (by rw [e]; exact ⟨0,rfl⟩)
    · exact bad j (by rw [e]; exact ⟨1,rfl⟩)
  apply future_live
  intro j _
  have alive := future_live (i := j) (fun k _ => high k)
  exact le_of_not_gt (fun lt => bad j (key_reaches (alive.small lt)))

theorem miss_forces (pn : 0 < n) (miss : ¬ReachesOne step n) :
    ∃ X p, Rim (Live 48) X p ∧ (∀ i, 512 ≤ X i) ∧
      63*p < 100*weight X p ∧ 3^weight X p < 2^p ∧ Nat.Coprime p (weight X p) := by
  have h := live_region (by decide : 0 < 48) ⟨_, miss_live pn miss 0⟩
  obtain ⟨X,p,r⟩ := h.circuit
  exact ⟨X,p,r,fun i => (r.alive i).jump,higher_floors r le_rfl,r.under,r.coprime h⟩

theorem sufficient (none : ¬∃ X p, Circuit X p ∧ ∀ i, 512 ≤ X i) : CollatzConjecture := by
  intro x px
  by_contra miss
  obtain ⟨X,p,r,hi,_⟩ := miss_forces px miss
  exact none ⟨X,p,r.toCircuit,hi⟩

theorem escape_forces (inj : InjectiveOrbit n) (pos : 0 < m) :
    ∃ X p, Rim (Live m) X p := by
  obtain ⟨j,high⟩ := (injectiveOrbit_iff_escape n).mp inj m
  exact (live_region pos ⟨_,future_live high⟩).circuit

theorem escape_limit (inj : InjectiveOrbit n) (under : 3^a < 2^c) (B : ℕ) :
    ∃ X p, Circuit X p ∧ (∀ i, B ≤ X i) ∧ B < p ∧
      a*p < c*weight X p ∧ 3^weight X p < 2^p ∧ Nat.Coprime p (weight X p) := by
  let s := B + 4^B + 3^a*2^c
  have pos : 0 < s := by unfold s; positivity
  obtain ⟨X,p,r⟩ := escape_forces inj pos
  exact ⟨X,p,r.toCircuit,fun i => le_trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) (r.high i),
    r.longer ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)),r.above under (Nat.le_add_left _ _),
    r.under,r.coprime (r.region pos)⟩


end
end Cuts
end ConjectureLab.Collatz
