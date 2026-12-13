module

public import ConjectureLab.CollatzCutPlateau
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Approach to the critical rate on increasing floors

The ceiling on the rate is strict on every circuit. For any rational
number below it an explicit floor already forces a larger rate.
Consequently periods on feasible floors tend to infinity.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Cuts
open Finset

noncomputable section

open Choices

variable {x a c m p : ℕ} {X : ℕ → ℕ}

theorem soft_power (px : 0 < x) (c : ℕ) :
    x*(x+1)^c + x^c ≤ (x+2^c)*x^c := by
  induction c with
  | zero => simp
  | succ c ih =>
    have h := Nat.mul_le_mul_right (x+1) ih
    have j := Nat.mul_le_mul_right ((x-1)*x^c) (show 1 ≤ 2^c by exact Nat.two_pow_pos c)
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero px.ne'
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one] at h j ⊢
    simp only [pow_succ]
    nlinarith only [h,j]

theorem clears (under : 3^a < 2^c) (large : 3^a*2^c ≤ m) :
    3^a*(3*m+1)^c < (2*(3*m))^c := by
  have pm : 0 < m := lt_of_lt_of_le (by positivity) large
  have pos : 0 < 3*m := by omega
  apply Nat.lt_of_mul_lt_mul_left (a := 3*m)
  have e : 3^a*(3*m+2^c) < 2^c*(3*m) := by
    have h := Nat.mul_le_mul_right (3*m) under
    change (3^a+1)*(3*m) ≤ 2^c*(3*m) at h
    nlinarith only [h,large,pm]
  calc
    _ = 3^a*(3*m*(3*m+1)^c) := by ring
    _ ≤ 3^a*((3*m+2^c)*(3*m)^c) :=
      Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans (soft_power pos c))
    _ = 3^a*(3*m+2^c)*(3*m)^c := by ring
    _ < 2^c*(3*m)*(3*m)^c := Nat.mul_lt_mul_of_pos_right e (by positivity)
    _ = _ := by rw [mul_pow 2]; ring

theorem Rim.under (r : Rim (Live m) X p) : 3^weight X p < 2^p := by
  simpa using r.attains.strict r.long

theorem Rim.above (r : Rim (Live m) X p) (under : 3^a < 2^c) (large : 3^a*2^c ≤ m) :
    a*p < c*weight X p := by
  have pm : 0 < m := lt_of_lt_of_le (by positivity) large
  simpa using r.attains.lower_rate (m := m) (fun _ h => h.floor)
    (pm.trans_le (r.high 0)) r.long (clears under large)

theorem Rim.longer (r : Rim (Live m) X p) (large : 4^c ≤ m) : c < p := by
  by_contra! le
  have e : 3^weight X p*2^p ≤ m := by
    refine le_trans (Nat.mul_le_mul_right _ r.under.le) ?_
    rw [← mul_pow]
    exact (Nat.pow_le_pow_right (by decide : 0 < 4) le).trans large
  have := r.above r.under e
  rw [Nat.mul_comm] at this
  exact (lt_irrefl _ this)


end
end Cuts
end ConjectureLab.Collatz
