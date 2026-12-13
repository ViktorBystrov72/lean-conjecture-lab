module

public import ConjectureLab.CollatzWheelCircuits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Counting both arcs of a circuit

Cut a circuit at two marked inputs. Their two visit counts add
to n, their two elapsed times to p, and their integer counts to w.
In particular each arc has the required bound on its gain.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace RecordWheel
open Finset

noncomputable section

open Choices Cuts Partners Savings Markers Separation Tally Transitions Itinerary ReturnRotation


variable {X : ℕ → ℕ} {p u n w t i j : ℕ}

structure Grid (X : ℕ → ℕ) (p u n w : ℕ) : Prop extends Tour X p u where
  size : visits X p = n
  elapsed : p = 19*n+27*w
  rises : u = 12*n+17*w
  rules : Schedule n w

theorem Tour.grid (f : Tour X p u) : ∃ n w, Grid X p u n w := by
  obtain ⟨w,a,b,c⟩ := f.parameters
  exact ⟨_,_,f,rfl,a,b,c⟩

theorem Grid.turn (g : Grid X p u n w) (i : ℕ) : Grid (fromTime X i) p u n w :=
  ⟨g.rotate i,(g.number i).trans g.size,g.elapsed,g.rises,g.rules⟩

theorem visits_add (X : ℕ → ℕ) (i j : ℕ) :
    visits X (i+j) = visits X i + visits (fromTime X i) j := by
  simp only [← visit_count,total,sum_range_add,fromTime]

theorem visits_mono (X : ℕ → ℕ) (le : i ≤ j) : visits X i ≤ visits X j := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [visits_add]
  omega

theorem visits_strict (lt : i < j) (v : Visit (X i)) : visits X i < visits X j := by
  have m := visits_mono X (show i+1 ≤ j from lt)
  rw [← visit_count,total,sum_range_succ,one reference (visit_iff.mp v)] at m
  rw [← visit_count,total]
  exact m

theorem Tour.arc (f : Tour X p u) (a : Visit (X 0)) (b : Visit (X t)) :
    Arc (X 0) (X t) t (weight X t) (visits X t) := by
  have hi (i : ℕ) : 297 ≤ X i := (show 297 ≤ 512 by decide).trans (f.high i)
  refine ⟨a,b,hi _,hi _,?_,?_⟩
  · rw [← visit_count]
    exact Tally.count reference.toLap (fun i _ => high_ref (hi i)) (fun i _ => f.edge i)
  · have path (i : ℕ) : Passage (fun _ => True) (X 0) i (weight X i) 0 (X i) := by
      induction i with
      | zero => simpa [weight] using Passage.start (A := fun _ => True) (x := X 0) trivial
      | succ i ih => rw [weight_next]; exact .binary ih (f.edge i) trivial
    simpa using (path t).scale_le

theorem Grid.cross (g : Grid X p u n w) (a : Visit (X 0)) (b : Visit (X t))
    (pos : 0 < t) (lt : t < p) :
    ∃ v, t+position (X 0) = 19*visits X t+27*v+position (X t) ∧
      Crossing n w (X 0) (X t) (visits X t) v := by
  have f := g.arc a b
  have r : Arc (X t) (X 0) (p-t) (weight (fromTime X t) (p-t)) (visits (fromTime X t) (p-t)) := by
    have l : fromTime X t 0 = X t := rfl
    have k : fromTime X t (p-t) = X 0 := by rw [fromTime,Nat.add_sub_of_le lt.le,g.loop]
    have z := (g.rotate t).arc (t := p-t) (l.symm ▸ b) (k.symm ▸ a)
    rwa [l,k] at z
  obtain ⟨v,e,h⟩ := f.count
  obtain ⟨j,d,q⟩ := r.count
  have z := visits_add X t (p-t)
  rw [Nat.add_sub_of_le lt.le,g.size] at z
  have hi : visits X t < n := (visits_strict lt b).trans_eq g.size
  have lo : 0 < visits X t := Nat.zero_le _ |>.trans_lt (visits_strict pos a)
  have sum : v+j=w := by have := g.elapsed; omega
  refine ⟨v,e,g.rules,a,b,lo,hi,by omega,?_,?_⟩
  · unfold excess
    linarith only [f.nonneg,h]
  · unfold excess
    rw [z,← sum]
    push_cast
    linarith only [r.nonneg,q]

end
end RecordWheel
end ConjectureLab.Collatz
