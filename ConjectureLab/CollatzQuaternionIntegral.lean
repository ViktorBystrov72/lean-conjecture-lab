module

public import ConjectureLab.CollatzQuaternionWord
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Lemmas

/-!
# Integral quaternion letters and their rational normalization

Reduction modulo a prime controls the numerator. Normalization to
unit length then gives the exact reduced denominator of one scalar.
-/

@[expose] public section
namespace ConjectureLab.Collatz.QuaternionDate
open scoped Quaternion

variable {R : Type*} [CommRing R]

/-- Cast each component of an integral quaternion. -/
def coordinates (R : Type*) [CommRing R] (u : ℍ[ℤ]) : ℍ[R] :=
  ⟨u.re,u.imI,u.imJ,u.imK⟩

/-- Change the coefficient ring of integral quaternion products. -/
def liftTo (R : Type*) [CommRing R] : ℍ[ℤ] →* ℍ[R] where
  toFun := coordinates R
  map_one' := by apply Quaternion.ext <;> simp [coordinates]
  map_mul' u v := by apply Quaternion.ext <;> simp [coordinates,sub_eq_add_neg]

theorem lift_re (u : ℍ[ℤ]) : (liftTo R u).re = (u.re : R) := rfl

theorem lift_norm (u : ℍ[ℤ]) : Quaternion.normSq (liftTo R u) =
    ((Quaternion.normSq u : ℤ) : R) := by
  simp [Quaternion.normSq_def',liftTo,coordinates]

theorem lift_product (R : Type*) [CommRing R] (u v : ℍ[ℤ]) (w : List Bool) :
    liftTo R (product u v w) = product (liftTo R u) (liftTo R v) w := by
  induction w with
  | nil => exact map_one _
  | cons b w ih => cases b <;> rw [product,product,map_mul,ih]

/-- The two letters have squared norm p. Three scalar parts must be
prime to p to prevent cancellation on every word. -/
structure Code (p : ℕ) (u v : ℍ[ℤ]) : Prop where
  prime : p.Prime
  large : 2 < p
  normU : Quaternion.normSq u = p
  normV : Quaternion.normSq v = p
  realU : ¬ (p : ℤ) ∣ u.re
  realV : ¬ (p : ℤ) ∣ v.re
  cross : ¬ (p : ℤ) ∣ (u*v).re

variable {p : ℕ} {u v : ℍ[ℤ]}

theorem Code.reduced (h : Code p u v) :
    Reduced (liftTo (ZMod p) u) (liftTo (ZMod p) v) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [← Nat.cast_ofNat,ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) h.large
  · rw [lift_norm,h.normU,Int.cast_natCast,ZMod.natCast_self]
  · rw [lift_norm,h.normV,Int.cast_natCast,ZMod.natCast_self]
  · rw [lift_re,ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h.realU
  · rw [lift_re,ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h.realV
  · rw [← map_mul,lift_re,ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h.cross

theorem Code.primitive (h : Code p u v) (a b : ℕ) (w : List Bool) :
    ¬ (p : ℤ) ∣ (product (u^a) (v^b) w).re := by
  let _ : Fact p.Prime := ⟨h.prime⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← lift_re,lift_product,map_pow,map_pow]
  exact (h.reduced.word a b w).base

/-- A letter of cost n uses the even power 2n to keep all coordinates rational. -/
def letter (p n : ℕ) (u : ℍ[ℤ]) : ℍ[ℚ] :=
  ((p : ℚ)^n)⁻¹ • (liftTo ℚ u)^(2*n)

theorem letter_unit (a : 0 < p) (b : Quaternion.normSq u = p) (n : ℕ) :
    Quaternion.normSq (letter p n u) = 1 := by
  have c : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.ne'
  rw [letter,Quaternion.normSq_smul,map_pow,lift_norm,b,Int.cast_natCast,
    Nat.mul_comm 2 n,pow_mul,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ (pow_ne_zero _ c))]

theorem normalized (p a b : ℕ) (u v : ℍ[ℤ]) (w : List Bool) :
    product (letter p a u) (letter p b v) w =
      ((p : ℚ)^cost a b w)⁻¹ • liftTo ℚ (product (u^(2*a)) (v^(2*b)) w) := by
  induction w with
  | nil => simp [product,cost]
  | cons j w ih =>
    cases j <;>
      rw [product,product,cost,ih,letter,map_mul,map_pow,smul_mul_assoc,mul_smul_comm,
          smul_smul,pow_add,mul_inv]

theorem denominator {z : ℤ} (hp : p.Prime) (h : ¬ (p : ℤ) ∣ z) (n : ℕ) :
    ((z : ℚ) / (p : ℚ)^n).den = p^n := by
  have cop : p.Coprime z.natAbs := hp.coprime_iff_not_dvd.mpr
    (fun a => h (Int.natCast_dvd.mpr a))
  have a : 0 < (↑(p^n : ℕ) : ℤ) := Int.natCast_pos.mpr (pow_pos hp.pos n)
  have b : z.natAbs.Coprime (↑(p^n : ℕ) : ℤ).natAbs := by
    rw [Int.natAbs_natCast]
    exact cop.symm.pow_right n
  have d := Rat.den_div_eq_of_coprime a b
  rw [Int.cast_natCast,Nat.cast_pow] at d
  exact Int.ofNat_inj.mp d

/-- The reduced denominator records any assigned pair of costs
exactly, regardless of the order of the letters. -/
theorem Code.product_den (h : Code p u v) (a b : ℕ) (w : List Bool) :
    (product (letter p a u) (letter p b v) w).re.den = p^cost a b w := by
  rw [normalized,Quaternion.re_smul,smul_eq_mul,lift_re,mul_comm,← div_eq_mul_inv]
  exact denominator h.prime (h.primitive _ _ _) _

end ConjectureLab.Collatz.QuaternionDate
