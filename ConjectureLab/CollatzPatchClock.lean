module

public import ConjectureLab.CollatzQuadraticPatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A two-position recurrence for the uniform inverse clock

The extra prefix costs at most 13·3^(r+l) shortcuts. It increases
the total precision by l while increasing the odd count by two.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Patches
open Finset

noncomputable section

open Partners Savings
open Positions Frontier

variable {r l t d h : ℕ}

theorem two_patch (h : l+2 ≤ r) : Patch (2*r) l 2 (13*3^(r+l)) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨c,u,ep⟩ := unit_return a
  let P := period a
  refine ⟨value (3^(a+1)) c 1 (18*3^l),fun z => ?_⟩
  obtain ⟨x,y,xy,yl,f⟩ := high_block h u z
  have lt : P*x < P*y+1 := Nat.lt_succ_of_le (Nat.mul_le_mul_left _ xy)
  have hi : P*y+1 < 13*3^(a+1+l) := by
    have t := Nat.mul_le_mul_left P yl
    have w : P*(18*3^l)=12*3^(a+1+l) := by
      unfold P period
      rw [pow_add 3 (a+1),pow_succ]
      ring
    have b : 1 < 3^(a+1+l) := Nat.pow_lt_pow_right (m := 0) (by decide) (by omega)
    omega
  refine ⟨_,Pattern.two lt hi,?_⟩
  rw [pow_succ 2,pow_mul 2,pow_mul 2,show P=period a from rfl,ep,mul_comm _ 2]
  exact f

theorem raise_two (h : l+2 ≤ r) (p : 0 < d) (q : Cover (2*r+2) d t) :
    Cover (2*r+l) (2+d) (13*3^(r+l)+t) := (two_patch h).cover p q

theorem recurrence (h : l+2 ≤ r) (p : 0 < d) :
    Positions.clock (2*r+l) (d+2) ≤ 13*3^(r+l)+Positions.clock (2*r+2) d := by
  rw [add_comm d]
  exact (clock_le (by omega)).mpr (raise_two h p (clock_covers _ p))

/-- Four odd positions suffice at ternary precision 7h+4,
with time at most 1552·3^(4h). -/
theorem four (p : 0 < h) : Cover (7*h) 4 (1552*3^(4*h)) := by
  have q := two_cover (2*h+1) (a := 2*(3*h)+2) (by omega) le_rfl
  have e := raise_two (show h+2 ≤ 3*h by omega) (by decide : 0 < 2) q
  rw [show 2*(3*h)+h=7*h by omega,show 3*h+h=4*h by omega] at e
  convert e using 1
  rw [← pow_mul,show (2*h+1+1)*2=4*h+4 by omega,pow_add]
  ring

theorem four_clock {a : ℕ} (p : 0 < h) (l : a ≤ 7*h) (b : 4 ≤ d) :
    Positions.clock a d+4 ≤ worst d+1552*3^(4*h) := by
  have e := (clock_le (by omega : 0 < d)).mpr
    (((four p).relax l).splice (by decide) b)
  have := (worst_bounds d).1
  omega

end
end Patches
end ConjectureLab.Collatz
