module

public import ConjectureLab.CollatzDyadicMinGuard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stabilization of the smallest fixed-depth preimage under doubling
-/

@[expose] public section
namespace ConjectureLab.Collatz.DyadicMin

open Finset Filter Partners Frontier Savings Spectrum
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


theorem possible (d n : ℕ) : ∃ x, orbit grow d x = orbit grow d n := ⟨n,rfl⟩

def left (d n : ℕ) := Nat.find (possible d n)

theorem left_image (d n : ℕ) : orbit grow d (left d n) = orbit grow d n :=
  Nat.find_spec (possible d n)

theorem left_le (e : orbit grow d x = orbit grow d n) : left d n ≤ x :=
  Nat.find_min' (possible d n) e

theorem left_self (d n : ℕ) : left d n ≤ n := left_le rfl

theorem left_pos (pn : 0 < n) (d : ℕ) : 0 < left d n :=
  (show Same n (left d n) from ⟨d,(left_image d n).symm⟩).pos pn

theorem left_guard (d n : ℕ) : Guard d (left d n) := by
  intro x _ e
  apply left_le
  rw [← left_image d n,e]
  simpa only [pow_one] using grow_scale d 1 x

theorem double (e : 2^(4*d) ∣ orbit grow d n) :
    left d (2*n) = 2*left d n := by
  have g (x : ℕ) : orbit grow d (2*x) = 2*orbit grow d x := by
    simpa only [pow_one] using grow_scale d 1 x
  have a := left_image d (2*n)
  rw [g] at a
  have u : 2 ∣ left d (2*n) := by
    by_contra h
    apply (guarded h (left_guard _ _)).1
    rw [a,pow_succ']
    exact Nat.mul_dvd_mul (dvd_refl _) e
  obtain ⟨x,v⟩ := u
  rw [v,g] at a
  refine le_antisymm (left_le (by rw [g,left_image,g])) ?_
  rw [v]
  exact Nat.mul_le_mul_left _ (left_le (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) a))

theorem raise (e : 2^(4*d) ∣ orbit grow d n) (k : ℕ) :
    left d (2^k*n) = 2^k*left d n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,double,ih,mul_assoc]
    rw [grow_scale]
    exact dvd_mul_of_dvd_right e _

end
end ConjectureLab.Collatz.DyadicMin
