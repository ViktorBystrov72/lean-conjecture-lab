module

public import ConjectureLab.CollatzLeftEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Cycles of the left endpoint rule

Applying the rule on a finite boundary eventually produces a cycle.
Its labels count all the ternary digits needed after halving.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CutPairs
open Finset

noncomputable section

open Choices Cuts

variable {A : ℕ → Prop} {X Z B Y F : ℕ → ℕ} {x y z w a b p q i j k H : ℕ}

def levels (B : ℕ → ℕ) (t : ℕ) := ∑ j ∈ range t, B j

theorem levels_next (B : ℕ → ℕ) (t : ℕ) : levels B (t+1) = levels B t + B t :=
  sum_range_succ _ _

structure LowerCycle (A : ℕ → Prop) (Z B : ℕ → ℕ) (q : ℕ) : Prop where
  long : 0 < q
  edge : ∀ i, Lower A (Z i) (B i) (Z (i+1))
  period : ∀ i, Z (i+q) = Z i
  least : ∀ t, 0 < t → t < q → Z t ≠ Z 0

theorem lower_cycle (h : Region A) : ∃ Z B q, LowerCycle A Z B q := by
  classical
  have e (z : ℕ) : ∃ b w, Leaf A z → Lower A z b w := by
    by_cases f : Leaf A z
    · obtain ⟨b,w,u⟩ := exists_lower h f
      exact ⟨b,w,fun _ => u⟩
    · exact ⟨0,0,fun l => (f l).elim⟩
  choose g f edge using e
  obtain ⟨z,hz⟩ := h.leaf_exists
  obtain ⟨C,bound⟩ := h.finite_cut
  let V (t : ℕ) := f^[t] z
  have ok (i : ℕ) : Leaf A (V i) := by
    induction i with
    | zero => exact hz
    | succ i ih =>
      rw [show V (i+1) = f (V i) from Function.iterate_succ_apply' _ _ _]
      exact (edge _ ih).dst
  have sub : Set.MapsTo V (range (C+1)) (range C) :=
    fun i _ => mem_range.mpr (bound _ (ok i))
  obtain ⟨i,j,lt,eq⟩ : ∃ i j, i < j ∧ V i = V j := by
    obtain ⟨i,_,j,_,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (by simp : (range C).card < (range (C+1)).card) sub
    rcases lt_or_gt_of_ne ne with l | r
    · exact ⟨i,j,l,eq⟩
    · exact ⟨j,i,r,eq.symm⟩
  let Y (t : ℕ) := V (i+t)
  have go (t : ℕ) : Y (t+1) = f (Y t) := by
    unfold Y V
    rw [← Nat.add_assoc,Function.iterate_succ_apply']
  have ex : ∃ q, 0 < q ∧ Y q = Y 0 :=
    ⟨j-i,by omega,by unfold Y; rw [Nat.add_sub_of_le lt.le,Nat.add_zero,eq]⟩
  let q := Nat.find ex
  obtain ⟨pos,ret⟩ := Nat.find_spec ex
  refine ⟨Y,fun t => g (Y t),q,pos,?_,?_,?_⟩
  · intro t
    rw [go]
    exact edge _ (ok (i+t))
  · intro t
    induction t with
    | zero => simpa [q] using ret
    | succ t ih => rw [Nat.succ_add,go (t+q),ih,go t]
  · exact fun t pt lt e => Nat.find_min ex lt ⟨pt,e⟩

theorem LowerCycle.loop (c : LowerCycle A Z B q) : Z q = Z 0 := by simpa using c.period 0

theorem LowerCycle.label (c : LowerCycle A Z B q) (h : Region A) (i : ℕ) : B (i+q) = B i := by
  have e := c.edge (i+q)
  rw [c.period] at e
  exact (e.unique (c.edge i) h).1

theorem LowerCycle.inside (c : LowerCycle A Z B q) (i : ℕ) : Leaf A (Z i) := (c.edge i).src

theorem LowerCycle.positive (c : LowerCycle A Z B q) (h : Region A) (i : ℕ) : 0 < Z i :=
  h.positive (c.inside i).1

theorem LowerCycle.sum_next (c : LowerCycle A Z B q) (f : ℕ → ℕ) :
    ∑ j ∈ range q, f (Z (j+1)) = ∑ j ∈ range q, f (Z j) := by
  have eq := sum_range_succ' (fun j => f (Z j)) q
  rw [sum_range_succ,c.loop] at eq
  exact (Nat.add_right_cancel eq).symm

theorem LowerCycle.simple (c : LowerCycle A Z B q) (h : Region A)
    (lt : i < j) (small : j < q) : Z i ≠ Z j := by
  intro eq
  have go (k : ℕ) : Z (i+k) = Z (j+k) := by
    induction k with
    | zero => exact eq
    | succ k ih =>
      have e := c.edge (i+k)
      rw [ih] at e
      exact (e.unique (c.edge (j+k)) h).2
  have a := go (q-i)
  rw [Nat.add_sub_of_le (show i ≤ q by omega),c.loop,show j+(q-i) = j-i+q by omega,
    c.period] at a
  exact c.least (j-i) (by omega) (by omega) a.symm

end
end CutPairs
end ConjectureLab.Collatz
