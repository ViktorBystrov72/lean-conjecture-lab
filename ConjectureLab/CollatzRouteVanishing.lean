module

public import ConjectureLab.CollatzRouteCubes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# All nonzero frequencies divisible by the initial modulus vanish
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Real

open Mixing
open scoped ComplexConjugate

theorem point_order (n x : ℕ) :
    point n x ^ 3 = 1 ↔ 27^n ∣ x := by
  rw [point,← pow_mul,root_test (by positivity),Nat.mul_dvd_mul_iff_right (by decide : 0 < 3)]

theorem amplitude_zero (h : 27^n ∣ x) (l : ¬27^(n+1) ∣ x) :
    amplitude (n+1) x = 0 := by
  have t : point (n+1) x ^ (3^(3+1)) = 1 := by
    rw [point,← pow_mul,root_test (by positivity : 0 < (27:ℕ)^(n+1)*3),pow_succ 27,
      show 3^(3+1) = (27:ℕ)*3 by decide,← mul_assoc]
    exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right h _) _
  have v := mt (point_order _ _).mp l
  unfold amplitude tone
  rw [show 27 = (3:ℕ)^3 by rfl] at *
  rw [complete t v,norm_zero]

theorem vanish (w : List Bool) (l : b+w.length=n) (p : 27^b ∣ x) (q : ¬27^n ∣ x) :
    product n x w = 0 := by
  induction w generalizing n x with
  | nil => simp at l; subst n; contradiction
  | cons c w ih =>
    rw [List.length_cons] at l
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [product,Nat.succ_sub_one]
    by_cases a : 27^j ∣ x
    · rw [amplitude_zero a q,zero_mul]
    have e := parent_eq (j+1) x c
    rw [Nat.succ_sub_one] at e
    have d := (e.dvd_iff (pow_dvd_pow 27 (by omega : b ≤ j))).mpr p
    have u := (cop b (span c)).dvd_of_dvd_mul_left d
    have t : ¬27^j ∣ parent (j+1) x c :=
      fun r => a ((e.dvd_iff (dvd_refl _)).mp (dvd_mul_of_dvd_right r _))
    rw [ih (by omega) u t,mul_zero]

theorem cube_eq (l : b+w.length=n) (p : ¬27^n ∣ x) :
    cube b n x w = product n x w ^ 3 := by
  rw [cube]
  split
  · rw [vanish w l (by assumption) p]
    norm_num
  rfl

end
end ConjectureLab.Collatz.Route
