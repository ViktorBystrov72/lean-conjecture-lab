module

public import ConjectureLab.CollatzLeftContact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# An exact count for paths against a left endpoint cycle

The reference labels and the rise count enter with opposite signs.
For a closed path the potentials cancel, leaving a determinant.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CutPairs
open Finset

noncomputable section

open Choices Cuts

variable {A : ℕ → Prop} {X Z B Y F : ℕ → ℕ} {x y z w a b p q i j k H : ℕ}

open scoped Classical in
def event (x z w : ℕ) := if Contact x z w then 1 else 0

theorem event_one : event x z w = 1 ↔ Contact x z w := by simp [event]
theorem event_zero : event x z w = 0 ↔ ¬Contact x z w := by simp [event]

theorem change (h : Region A) (xy : Allowed x y) (g : Lower A z b w)
    (safe : A y ∨ w ≤ 3*y) (big : z ≤ 3^H) (large : w ≤ 3^H) :
    rankAt H y w + b = rankAt H x z + rise x y + event x z w := by
  have bounds := change_bounds h xy g big large
  by_cases ok : Contact x z w
  · have := contact_forces h xy g large ok
    rw [event_one.mpr ok]
    omega
  · have := mt (forces_contact h xy g safe big large) ok
    rw [event_zero.mpr ok]
    omega

def height (Z : ℕ → ℕ) (q x : ℕ) := ∑ i ∈ range q, rankAt (offset Z q) x (Z i)

def score (Z : ℕ → ℕ) (q x : ℕ) := ∑ i ∈ range q, event x (Z i) (Z (i+1))

def total (Z : ℕ → ℕ) (q : ℕ) (X : ℕ → ℕ) (p : ℕ) := ∑ j ∈ range p, score Z q (X j)

def Safe (A : ℕ → Prop) (Z : ℕ → ℕ) (q y : ℕ) := A y ∨ ∀ i < q, Z i ≤ 3*y

theorem LowerCycle.next_safe (c : LowerCycle A Z B q) (s : Safe A Z q y) (lt : i < q) :
    A y ∨ Z (i+1) ≤ 3*y := by
  refine s.imp_right (fun b => ?_)
  rcases lt_or_eq_of_le (show i+1 ≤ q from lt) with l|e
  · exact b _ l
  · rw [e,c.loop]
    exact b _ c.long

theorem LowerCycle.next_below (c : LowerCycle A Z B q) (lt : i < q) :
    Z (i+1) ≤ 3^offset Z q := by
  rcases lt_or_eq_of_le (show i+1 ≤ q from lt) with l|e
  · exact (Nat.le_succ _).trans (below_offset l)
  · rw [e,c.loop]
    exact (Nat.le_succ _).trans (below_offset c.long)

theorem LowerCycle.step_count (c : LowerCycle A Z B q) (h : Region A)
    (xy : Allowed x y) (s : Safe A Z q y) :
    height Z q y + levels B q = height Z q x + q*rise x y + score Z q x := by
  have one (i : ℕ) (hi : i ∈ range q) :=
    change h xy (c.edge i) (c.next_safe s (mem_range.mp hi))
      ((Nat.le_succ _).trans (below_offset (X := Z) (mem_range.mp hi)))
      (c.next_below (mem_range.mp hi))
  have eq := sum_congr rfl one
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,card_range,
    c.sum_next (fun w => rankAt (offset Z q) y w)] at eq
  exact eq

theorem LowerCycle.path (c : LowerCycle A Z B q) (h : Region A)
    (walk : ∀ i < p, Allowed (X i) (X (i+1))) (s : ∀ i < p, Safe A Z q (X (i+1))) :
    height Z q (X p) + p*levels B q =
      height Z q (X 0) + q*weight X p + total Z q X p := by
  induction p with
  | zero => simp [total,weight]
  | succ p ih =>
    have prev := ih (fun i lt => walk i (by omega)) (fun i lt => s i (by omega))
    have e := c.step_count h (walk p (by omega)) (s p (by omega))
    have add : total Z q X (p+1) = total Z q X p + score Z q (X p) := sum_range_succ _ _
    rw [add,weight_next,Nat.succ_mul,Nat.mul_add]
    omega

theorem LowerCycle.determinant (c : LowerCycle A Z B q) (h : Region A)
    (walk : ∀ i < p, Allowed (X i) (X (i+1))) (s : ∀ i < p, Safe A Z q (X (i+1)))
    (back : X p = X 0) :
    p*levels B q = q*weight X p + total Z q X p := by
  have e := c.path h walk s
  rw [back] at e
  omega

end
end CutPairs
end ConjectureLab.Collatz
