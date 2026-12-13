module

public import ConjectureLab.CollatzTallyCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Disjoint code words for a separated lap

If the successor of a high input is reached from a code word, the
successor of the corresponding reference vertex is its ternary
prefix. Separation permits at most one such reference vertex.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Tally
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation

variable {X Y : ℕ → ℕ} {p u i j z w x y a b q v : ℕ}

theorem even_step (xy : Allowed x y) (even : x%2 = 0) : x = 2*y := by
  rcases xy with h|⟨h,_⟩ <;> omega

theorem next_prefix (xy : Allowed x y) (zw : Allowed z w) (even : x%2 = 0)
    (e : z/3^a=x+1) : w/3^(rise z w+a) = y := by
  rw [pow_add,← Nat.div_div_eq_div_mul,drop_one zw,Nat.div_div_eq_div_mul,Nat.mul_comm,
    ← Nat.div_div_eq_div_mul,e,even_step xy even]
  omega

theorem edge_leaf (c : Base X p u) (le : i ≤ p) : Leaf (cover X p) (X i) := by
  have h := c.rim.inside i
  rwa [roll_initial c.toLap le] at h

theorem leaves_unique {A : ℕ → Prop} (h : Region A) (hx : Leaf A x) (hy : Leaf A y)
    (eq : w/3^a = x) (eq' : w/3^b = y) : x = y := by
  have one {a b x y : ℕ} (le : a ≤ b) (l : Leaf A x) (r : Leaf A y)
      (e : w/3^a=x) (f : w/3^b=y) : x=y := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [pow_add,← Nat.div_div_eq_div_mul,e] at f
    rcases Nat.eq_zero_or_pos d with rfl|pd
    · simpa using f
    · exact (l.excludes h pd (f.symm ▸ r.1)).elim
  rcases le_total a b with le|le
  · exact one le hx hy eq eq'
  · exact (one le hy hx eq' eq).symm

theorem unique (c : Base X p u) (li : i < p) (lj : j < p)
    (a : Code (X i) z) (b : Code (X j) z) : i = j := by
  obtain ⟨ei,_,ti⟩ := a
  obtain ⟨ej,_,tj⟩ := b
  have eq := leaves_unique c.region (edge_leaf c li) (edge_leaf c lj)
    (next_prefix (c.edge _ li) (shortcut_allowed _) ei ti)
    (next_prefix (c.edge _ lj) (shortcut_allowed _) ej tj)
  have same : X i = X j := by
    rw [even_step (c.edge i li) ei,even_step (c.edge j lj) ej,eq]
  by_contra ne
  apply c.free i j li lj ne 0
  simpa using same

def Seen (X : ℕ → ℕ) (p z : ℕ) : Prop := ∃ i < p, Code (X i) z

theorem one (c : Base X p u) (some : Seen X p z) : hits X p z = 1 := by
  obtain ⟨i,lt,ok⟩ := some
  unfold hits
  rw [sum_eq_single_of_mem i (mem_range.mpr lt)]
  · exact bit_one.mpr ok
  · exact fun j hj ne => bit_zero.mpr (fun b => ne (unique c (mem_range.mp hj) lt b ok))

theorem zero (none : ¬Seen X p z) : hits X p z = 0 :=
  sum_eq_zero fun i hi => bit_zero.mpr (fun c => none ⟨i,mem_range.mp hi,c⟩)

open scoped Classical in
def times (X : ℕ → ℕ) (p : ℕ) (Y : ℕ → ℕ) (q : ℕ) :=
  (range q).filter (fun j => Seen X p (Y j))

theorem size (c : Base X p u) (Y : ℕ → ℕ) (q : ℕ) : total X p Y q = (times X p Y q).card := by
  classical
  unfold total times
  have eq (j : ℕ) : hits X p (Y j) = if Seen X p (Y j) then 1 else 0 := by
    split
    · exact one c (by assumption)
    · exact zero (by assumption)
  rw [sum_congr rfl (fun j (_ : j ∈ range q) => eq j),← sum_filter]
  simp

theorem positions (c : Base X p u) (d : Lap Y q v) (hi : ∀ j < q, High X p (Y j)) :
    q*u + (times X p Y q).card = p*v := by
  rw [← size c]
  exact determinant c.toLap d hi

end
end Tally
end ConjectureLab.Collatz
