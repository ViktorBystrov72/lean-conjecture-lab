module

public import ConjectureLab.CollatzCutCircuit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Rounding at a ternary boundary

A scaled integer cannot cross a scaled boundary cell without
being one of its ternary prefixes. This supplies a one-sided
comparison for a path against a circuit of boundary cells.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Cuts
open Finset

noncomputable section

open Choices

variable {A : ℕ → Prop} {x y z w i j : ℕ}

/-- Move a lower endpoint to the upper endpoint of the same cell. -/
theorem Leaf.round (hz : Leaf A z) (h : Region A) (ax : A x)
    (less : 3^i * x < 3^j * (z+1)) :
    3^i * (x+1) ≤ 3^j * (z+1) := by
  rcases le_or_gt i j with le | lt
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [pow_add, Nat.mul_assoc] at less ⊢
    exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left less))
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le lt.le
    rw [pow_add, Nat.mul_assoc] at less ⊢
    have lo := Nat.lt_of_mul_lt_mul_left less
    apply Nat.mul_le_mul_left
    by_contra! hi
    have l : x ≤ z/3^d := (Nat.le_div_iff_mul_le (by positivity)).mpr
      (by rw [Nat.mul_comm]; omega)
    have r : z/3^d < x+1 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      (by rw [Nat.mul_comm]; omega)
    exact hz.excludes h (show 0 < d by omega) (by rwa [show z/3^d = x by omega])

/-- The same comparison propagates through one binary move on each
path. The second path need only have its destination on the boundary. -/
theorem compare_step (h : Region A) (ay : A y) (hw : Leaf A w)
    (xy : Allowed x y) (zw : Allowed z w)
    (start : 3^i * (x+1) ≤ 3^j * (z+1)) :
    3^(i + rise z w) * (y+1) ≤ 3^(j + rise x y) * (w+1) := by
  apply hw.round h ay
  apply Nat.lt_of_mul_lt_mul_left (a := 2)
  have a := (rise_bounds xy).1
  have b := (rise_bounds zw).2
  calc
    _ = (3^i * 3^rise z w) * (2*y) := by rw [pow_add]; ring
    _ < (3^i * 3^rise z w) * (3^rise x y * (x+1)) :=
      Nat.mul_lt_mul_of_pos_left a (by positivity)
    _ = (3^rise z w * 3^rise x y) * (3^i * (x+1)) := by ring
    _ ≤ (3^rise z w * 3^rise x y) * (3^j * (z+1)) := Nat.mul_le_mul_left _ start
    _ = (3^j * 3^rise x y) * (3^rise z w * (z+1)) := by ring
    _ ≤ (3^j * 3^rise x y) * (2*(w+1)) := Nat.mul_le_mul_left _ b
    _ = _ := by rw [pow_add]; ring

theorem compare_drop (h : Region A) (ax : A (x/3)) (hz : Leaf A z)
    (start : 3^i * (x+1) ≤ 3^j * (z+1)) :
    3^(i+1) * (x/3+1) ≤ 3^j * (z+1) := by
  apply hz.round h ax
  rw [pow_succ, Nat.mul_assoc]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)) start

/-- Different boundary cells have distinct right endpoints even after
scaling by unrelated nonnegative powers of three. -/
theorem Leaf.separated (hx : Leaf A x) (hz : Leaf A z) (h : Region A)
    (eq : 3^i * (x+1) = 3^j * (z+1)) : i = j ∧ x = z := by
  have aux {x z i j : ℕ} (hx : Leaf A x) (hz : Leaf A z)
      (eq : 3^i * (x+1) = 3^j * (z+1)) (lt : j < i) : False := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le lt.le
    rw [pow_add, Nat.mul_assoc] at eq
    have e := Nat.mul_left_cancel (by positivity) eq
    have l : x ≤ z/3^d := (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      rw [Nat.mul_comm]
      rw [Nat.mul_add, Nat.mul_one] at e
      have : 0 < 3^d := by positivity
      omega)
    have r : z/3^d < x+1 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      (by rw [Nat.mul_comm, e]; omega)
    exact hz.excludes h (show 0 < d by omega) (by rw [show z/3^d = x by omega]; exact hx.1)
  have e : i = j := le_antisymm (le_of_not_gt (aux hx hz eq)) (le_of_not_gt (aux hz hx eq.symm))
  subst j
  exact ⟨rfl, Nat.succ.inj (Nat.mul_left_cancel (by positivity) eq)⟩

end
end Cuts
end ConjectureLab.Collatz
