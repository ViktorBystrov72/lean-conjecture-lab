module

public import ConjectureLab.CollatzStripLast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Both sides of the final string of copies

A sufficiently close pair of powers excludes the initial state.
Trace back from the last copy to the preceding failure. This failure
is at an even input, and there are at least two consecutive copies.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace PrefixForest
open Finset

noncomputable section

open Choices Partners Savings Frontier Markers Separation Tally

variable {p u x y z k a b r s t : ℕ}

variable {n i j : ℕ}

theorem previous_gap (pn : 0<n) (s : Strip p u (path n (j+1)))
    (g : ¬Strip p u (path n j)) : ¬Prefix p (path n j) := by
  intro h
  have px : 0 < path n j := shortcut_positive pn j
  obtain ⟨_,a,_⟩ := (prefix_iff px).mp h
  rw [path,shortcut_orbit_add] at s
  exact g ((a.adjacent s) ▸ a)

theorem trace_back (pn : 0<n) (start : ¬Strip p u n) (stop : Strip p u (path n i)) :
    ∃ j t, j+1+t=i ∧ ¬Prefix p (path n j) ∧ Trail p u (path n (j+1)) t (path n i) := by
  obtain ⟨j,⟨lo,g⟩,after⟩ := last_index (fun j => j ≤ i ∧ ¬Strip p u (path n j))
    ⟨Nat.zero_le _,start⟩ ⟨i+1,fun t lt e => by have := e.1; omega⟩
  have lt : j < i := lt_of_le_of_ne lo (fun e => g (e.symm ▸ stop))
  have all (m : ℕ) (le : j+m ≤ i) (pos : 0<m) : Strip p u (path n (j+m)) :=
    by_contra fun h => after m pos ⟨le,h⟩
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le lt
  refine ⟨j,t,rfl,previous_gap pn (all 1 (by omega) (by decide)) g,⟨?_,?_⟩⟩
  · rw [path,path,← shortcut_orbit_add]; rfl
  · intro a le
    rw [path,path,← shortcut_orbit_add,add_assoc]
    exact all _ (by omega) (by omega)

structure Block (n p u j t : ℕ) : Prop where
  before : ¬Prefix p (path n j)
  trail : Trail p u (path n (j+1)) t (path n (j+1+t))
  sink : Sink p u (path n (j+1+t))
  last : Final n p (j+1+t)

theorem Block.enter (h : Block n p u j t) :
    path n j % 2 = 0 ∧ 2^p ≤ 2*excess p u (path n (j+1)) := by
  have f := h.trail.first
  unfold path at f ⊢
  rw [shortcut_orbit_add] at f ⊢
  exact entry f h.before

theorem Block.long (h : Block n p u j t) : 0<t := by
  have lo := h.enter.2
  have hi := h.sink.low
  by_contra! le
  rw [Nat.eq_zero_of_le_zero le,add_zero] at hi
  omega

theorem Block.pair (h : Block n p u j t) :
    Prefix p (path n (j+1)) ∧ Prefix p (path n (j+2)) := by
  refine ⟨h.trail.first.ternary,?_⟩
  have m := h.trail.copies 1 h.long
  rw [path,path,← shortcut_orbit_add] at m
  exact m

theorem block_forced (pn : 0<n) (inj : InjectiveOrbit n)
    (near : Near (2*(n+1)^2) p u) : ∃ j t, Block n p u j t := by
  have small := near.smaller (show n ≤ 2*(n+1)^2 by nlinarith)
  obtain ⟨i,g⟩ := crossing inj pn small
  obtain ⟨_,_,_,r⟩ := g.returns
  have s := strict_sink r
  obtain ⟨j,t,e,a,b⟩ := trace_back (i:=i) pn (fun h => h.far near) s.member
  subst i
  exact ⟨j,t,a,b,s,final_of_last pn small g⟩

theorem blocks_at_records (pn : 0<n) (inj : InjectiveOrbit n) :
    ∃ Q, ∀ p u, Q < p → Record p u → ∃ j t, Block n p u j t := by
  obtain ⟨q,v,h⟩ := near_exists (2*(n+1)^2)
  exact ⟨q,fun _ _ lt r => block_forced pn inj (r.later lt h)⟩

end
end PrefixForest
end ConjectureLab.Collatz
