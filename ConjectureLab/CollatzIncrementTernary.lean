module

public import ConjectureLab.CollatzIncrementDifference
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The three ternary lifts of a target and their inverse increments
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open InverseMass

theorem correction_shift (d i z : ℕ) : correction d (3^d*i+z) = correction d z := by
  rw [← correction_mod d (3^d*i+z),Nat.mul_add_mod,correction_mod]

theorem diff_bounds (l : 0 < d) (p : Optimal d s y z) :
    gain s d * bonus y / 16 ≤ diff d z ∧ diff d z ≤ gain (time (d+1) z) d := by
  by_cases o : 2 ∣ z
  · have a : 0 < s := l.trans_le (p.path.2.symm.trans_le (oddSteps_le _ _))
    have h := (transfer (i:=3) a).mpr p
    have f : ¬2 ∣ 3^d*3+z := by have := power_odd d; omega
    have e := diff_odd l f h
    have b : bonus (2^s*3+y) = bonus y := by simp [bonus,Nat.add_mod]
    have c : correction (d+1) (3^(d+1)+z) = correction (d+1) z := by
      simpa only [mul_one] using correction_shift (d+1) 1 z
    rw [b,diff,correction_shift d 3,← pow_succ,c,time,Nat.add_mod_left] at e
    exact e
  exact diff_odd l o p

theorem lift_bounds (l : 0 < d) (p : Optimal d s y z) (i : ℕ) :
    gain s d * bonus (2^s*i+y) / 16 ≤ diff d (3^d*i+z) ∧
    diff d (3^d*i+z) ≤ gain (time (d+1) (3^d*i+z)) d := by
  have a : 0 < s := l.trans_le (p.path.2.symm.trans_le (oddSteps_le _ _))
  exact diff_bounds l ((DyadicMin.transfer a).mpr p)

theorem bonuses (f : ℝ → ℝ) (s y : ℕ) :
    ∑ i ∈ range 3, f (bonus (2^s*i+y)) = f (-3) + f 4 + f 8 := by
  have u : ¬3 ∣ 2^s := by simpa using unit_scale (x:=1) (by decide) s
  have e : (2^s)%3 = 1 ∨ (2^s)%3 = 2 := by omega
  have a : y%3 = 0 ∨ y%3 = 1 ∨ y%3 = 2 := by omega
  rw [sum_range_succ,sum_range_succ,sum_range_one]
  unfold bonus
  rcases e with e|e <;> rcases a with a|a|a <;>
    norm_num [Nat.add_mod,Nat.mul_mod,e,a] <;> ring

end
end ConjectureLab.Collatz.Increments
