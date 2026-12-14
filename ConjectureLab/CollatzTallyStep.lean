module

public import ConjectureLab.CollatzTallyRounding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Exact change of the potential at a high input

The height hypothesis keeps both changes of scale on the
nonnegative side after removing the common offset. The next
actual vertex may fall below the height threshold.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Tally
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation

variable {H x y z w m n i : ℕ}

theorem unshift {b s : ℕ} (lt : s < 3*b)
    (test : ∀ j : ℕ, m ≤ j ↔ 3^i*b ≤ 3^j*s) :
    ∃ n, m = i+n ∧ ∀ a : ℕ, n ≤ a ↔ b ≤ 3^a*s := by
  have le : i ≤ m := by
    by_contra! bad
    have h := (test m).mp le_rfl
    have h' := Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by decide : 0 < 3) bad)
    have t := h'.trans h
    rw [pow_succ,Nat.mul_assoc] at t
    exact not_lt_of_ge (Nat.le_of_mul_le_mul_left t (by positivity)) lt
  obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le le
  refine ⟨n,e,fun a => ?_⟩
  have spec := test (i+a)
  rwa [e,Nat.add_le_add_iff_left,pow_add,Nat.mul_assoc,
    Nat.mul_le_mul_left_iff (by positivity)] at spec

theorem compare_next (xy : Allowed x y) (zw : Allowed z w) (j : ℕ) :
    3^(H+rise x y)*(w+1) ≤ 3^j*(y+1) ↔ 3^(H+rise z w)*top z ≤ 3^j*top x := by
  rw [← Nat.mul_le_mul_left_iff (show 0 < 2 by decide),Nat.mul_left_comm 2,
    top_edge zw,Nat.mul_left_comm 2,top_edge xy,pow_add,pow_add]
  have eq : 3^H*3^rise x y*(3^rise z w*top z) =
      3^rise x y*(3^H*3^rise z w*top z) := by ring
  rw [eq,Nat.mul_left_comm (3^j),Nat.mul_le_mul_left_iff (by positivity)]

theorem change (xy : Allowed x y) (zw : Allowed z w) (big : y+1 ≤ 3^H) (hi : x ≤ 3*z) :
    scale H y w + rise x y + bit x z = scale H x z + rise z w := by
  have old (j : ℕ) : scale H x z ≤ j ↔ 3^H*(z+1) ≤ 3^j*(x+1) := scale_le
  have new (j : ℕ) :
      scale H y w + rise x y ≤ j ↔ 3^(H+rise z w)*top z ≤ 3^j*top x :=
    (scale_add_le big).trans (compare_next xy zw j)
  obtain ⟨m,before,h⟩ := unshift (by omega : x+1 < 3*(z+1)) old
  obtain ⟨n,after,t⟩ := unshift (by have := bounds x; have := bounds z; omega :
    top x < 3*top z) new
  have e := drop_exact h (fun a => (t a).trans top_le)
  omega

end
end Tally
end ConjectureLab.Collatz
