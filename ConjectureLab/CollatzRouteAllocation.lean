module

public import ConjectureLab.CollatzRouteTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharing the odd count between the initial interval and a branching tree
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Routing Real

variable {d r s z u D B T : ℕ}

variable {H : ℕ}

def early (d : ℕ) := Routing.clock d - d/250000

theorem Block.allocate (b : Block B k) (l : H+B*(H+reserve k+B) ≤ d)
    (t0 : early d ≤ t) :
    ∃ m, d/165 ≤ m*(B/165+2) ∧ H+B*m ≤ d ∧
      H+Routing.clock (d-B*m)+(k*m+reserve k) ≤ t := by
  let m := (d-H)/B
  have p := b.positive
  have a : H+reserve k+B ≤ m :=
    (Nat.le_div_iff_mul_le p).mpr (by rw [mul_comm]; omega)
  have f : B*m+(d-H)%B = d-H := Nat.div_add_mod _ _
  have u := Nat.mod_lt (d-H) p
  refine ⟨m,?_,by omega,?_⟩
  · have e := Nat.mul_le_mul_left m (by omega : B ≤ 165*(B/165)+164)
    rw [mul_comm m B,mul_add,mul_left_comm m 165,mul_comm m 164] at e
    rw [mul_add,mul_comm m 2]
    omega
  have e := Nat.mul_le_mul_right m b.saving
  rw [mul_assoc,mul_assoc 199523,add_mul,one_mul] at e
  have v : m ≤ B*m := Nat.le_mul_of_pos_left _ p
  unfold early at t0
  unfold Routing.clock at *
  omega

theorem Block.room (b : Block B k) {q : ℕ} (p : 0 < q) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ d : ℕ, n^(q+1) ≤ d^q →
      ∃ H, Threshold n H ∧ H+B*(H+reserve k+B) ≤ d := by
  let A := B*(reserve k+B)
  filter_upwards [simultaneous p (2*(1+B)),Filter.eventually_ge_atTop (2*A)]
    with n h g
  obtain ⟨H,l,u⟩ := h
  intro d w
  have i : n ≤ d := by
    apply (Nat.pow_le_pow_iff_left p.ne').mp
    have r : 0 < n := by
      have j : 0 < A := Nat.mul_pos b.positive (by have := b.positive; omega)
      omega
    exact (Nat.pow_le_pow_right r (by omega : q ≤ q+1)).trans w
  have j := (Nat.pow_le_pow_iff_left p.ne').mp (l.trans w)
  refine ⟨H,u,?_⟩
  unfold A at g
  linarith only [j,i,g]

end
end ConjectureLab.Collatz.Route
