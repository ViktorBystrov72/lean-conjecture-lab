module

public import ConjectureLab.CollatzLinearRouteCenter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first-arrival window stays inside the dyadic interval
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearRoute

open Finset Route Real
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t l d r : ℕ} {a : Bool} {w v u : List Bool}
variable {e f : List ℤ} {z : ℝ}
variable {X Z : ℕ}

theorem expansion (l : 12*k ≤ d) (u : d ≤ 12*k+1) :
    4*2^(2*d) ≤ 3^d*2^(5*k+3) := by
  have q : (2:ℕ)^(24*k) ≤ 3^(12*k)*2^(5*k) := by
    rw [pow_mul,pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left (by decide) k
  have z := Nat.zero_le (2^(24*k))
  rcases show d=12*k ∨ d=12*k+1 by omega with rfl|rfl
  · rw [show 2*(12*k)=24*k by omega,pow_add 2 (5*k)]
    linarith only [q,z]
  rw [show 2*(12*k+1)=24*k+2 by omega,pow_add 2 (24*k),pow_add 2 (5*k),pow_succ 3]
  linarith only [q,z]

theorem space (l : 12*k ≤ d) (u : d ≤ 12*k+1) (a : 2^(5*k+3)*Z ≤ X) :
    4*(2^(2*d)*Z) ≤ 3^d*X := by
  have h := Nat.mul_le_mul_right Z (expansion l u)
  rw [mul_assoc,mul_assoc] at h
  exact h.trans (Nat.mul_le_mul_left _ a)

theorem Inside.enough (s : Inside X Z d t) (p : 0 < Z)
    (a : 4*(2^(2*d)*Z) ≤ 3^d*X) : early d ≤ t := by
  have h := s.1
  have g : 2*d ≤ t := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_mul_le_mul_right (by omega) p)
  unfold early Routing.clock
  omega

theorem Inside.location (s : Inside X Z d t) (p : 0 < Z)
    (a : 4*(2^(2*d)*Z) ≤ 3^d*X) (g : Window d t Z x) : X < x ∧ x < 2*X := by
  have f : 2^precision d ≤ 2^(2*d)*Z :=
    (Nat.pow_le_pow_right (by decide) (by unfold precision Routing.clock; omega)).trans
      (Nat.le_mul_of_pos_right _ p)
  obtain ⟨h,i⟩ := s
  obtain ⟨q,v⟩ := g
  have r : 3^d*X < 3^d*x := by omega
  have b : 3^d*x < 3^d*(2*X) := by rw [mul_left_comm]; omega
  exact ⟨Nat.lt_of_mul_lt_mul_left r,Nat.lt_of_mul_lt_mul_left b⟩

end
end ConjectureLab.Collatz.LinearRoute
