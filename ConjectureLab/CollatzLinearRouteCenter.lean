module

public import ConjectureLab.CollatzLinearRouteWindows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Putting rational centers inside a prescribed dyadic interval
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearRoute

open Finset Route Real
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t l d r : ℕ} {a : Bool} {w v u : List Bool}
variable {e f : List ℤ} {z : ℝ}
variable {X Z A : ℕ}

/-- Moving to the next odd count changes a center by the factor 2/3
if one shortcut is added as well. -/
def Inside (X Z d t : ℕ) : Prop :=
  4*(3^d*X) ≤ 3*(2^t*Z) ∧ 2^t*Z < 2*(3^d*X)

theorem double_to (p : 0 < Z) (q : Z ≤ A) :
    ∃ t : ℕ, 4*A ≤ 3*(2^t*Z) ∧ 3*(2^t*Z) < 8*A := by
  have h : ∃ t : ℕ, 4*A ≤ 3*(2^t*Z) := by
    have u := Nat.lt_two_pow_self (n:=4*A)
    exact ⟨4*A,by have := Nat.le_mul_of_pos_right (2^(4*A)) p; omega⟩
  have a := Nat.find_spec h
  have b : Nat.find h ≠ 0 := by
    intro e
    rw [e,pow_zero,one_mul] at a
    omega
  have c := Nat.find_min h (show Nat.find h-1 < Nat.find h by omega)
  refine ⟨_,a,?_⟩
  rw [← Nat.sub_add_cancel (by omega : 1 ≤ Nat.find h),pow_succ',mul_assoc]
  omega

theorem center (p : 0 < Z) (q : Z ≤ X) (d : ℕ) :
    ∃ i t, d ≤ i ∧ i ≤ d+1 ∧ Inside X Z i t := by
  obtain ⟨t,a,m⟩ := double_to p (q.trans (Nat.le_mul_of_pos_left X (by positivity : 0 < (3:ℕ)^d)))
  by_cases l : 2^t*Z < 2*(3^d*X)
  · exact ⟨d,t,le_rfl,by omega,a,l⟩
  refine ⟨d+1,t+1,by omega,le_rfl,?_⟩
  rw [Inside,pow_succ',pow_succ',mul_assoc,mul_assoc 2 (2^t)]
  omega

theorem scales (p : 0 < Z) (a : 8*Z ≤ X) :
    ∃ k : ℕ, 2^(5*k+3)*Z ≤ X ∧ X < 2^(5*k+8)*Z := by
  let j := (X/Z).log2
  have q : 8 ≤ X/Z := (Nat.le_div_iff_mul_le p).mpr a
  have g : 3 ≤ j := by
    apply le_of_not_gt
    exact fun l => q.not_gt ((Nat.log2_lt (by omega)).mp l)
  let k := (j-3)/5
  refine ⟨k,(Nat.le_div_iff_mul_le p).mp ?_,(Nat.div_lt_iff_lt_mul p).mp ?_⟩
  · exact (Nat.pow_le_pow_right (by decide) (by unfold k; omega : 5*k+3 ≤ j)).trans
      (Nat.log2_self_le (by omega))
  exact (Nat.log2_lt (by omega)).mp (by change j < _; unfold k; omega)

end
end ConjectureLab.Collatz.LinearRoute
