module

public import Mathlib.Algebra.Quaternion
import Mathlib.Tactic.Ring

/-!
# Scalar parts of products of two isotropic quaternions

The argument takes place after reducing integral quaternions modulo
a prime. Five scalar nonvanishing conditions are preserved by every
letter. In particular the first condition survives arbitrary words.
-/

@[expose] public section
namespace ConjectureLab.Collatz.QuaternionDate
open scoped Quaternion

variable {R : Type*} [CommRing R]

/-- Ordered product, with the first factor on the left. -/
def product (u v : ℍ[R]) : List Bool → ℍ[R]
  | [] => 1
  | false :: w => u * product u v w
  | true :: w => v * product u v w

/-- Two nonnegative costs, one for each letter. -/
def cost (a b : ℕ) : List Bool → ℕ
  | [] => 0
  | false :: w => a + cost a b w
  | true :: w => b + cost a b w

/-- Conditions on the two letters in the residue field. -/
structure Reduced (u v : ℍ[R]) : Prop where
  two : (2 : R) ≠ 0
  normU : Quaternion.normSq u = 0
  normV : Quaternion.normSq v = 0
  realU : u.re ≠ 0
  realV : v.re ≠ 0
  cross : (u*v).re ≠ 0

/-- Nonvanishing of the scalar component after each reduced prefix. -/
structure Solid (u v z : ℍ[R]) : Prop where
  base : z.re ≠ 0
  left : (u*z).re ≠ 0
  right : (v*z).re ≠ 0
  lr : (u*(v*z)).re ≠ 0
  rl : (v*(u*z)).re ≠ 0

variable {u v z : ℍ[R]}

theorem Reduced.swap (h : Reduced u v) : Reduced v u := by
  refine ⟨h.two,h.normV,h.normU,h.realV,h.realU,?_⟩
  rw [show (v*u).re = (u*v).re by rw [Quaternion.re_mul,Quaternion.re_mul]; ring]
  exact h.cross

theorem Solid.swap (h : Solid u v z) : Solid v u z :=
  ⟨h.base,h.right,h.left,h.rl,h.lr⟩

theorem square (h : Quaternion.normSq u = 0) :
    u*u = (2*u.re) • u := by
  have hz : star u * u = 0 := by rw [Quaternion.star_mul_self,h,Quaternion.coe_zero]
  calc
    u*u = (u+star u)*u := by rw [add_mul,hz,add_zero]
    _ = _ := by rw [Quaternion.self_add_star',Quaternion.coe_mul_eq_smul]

theorem triple (h : Quaternion.normSq u = 0) (v : ℍ[R]) :
    u*v*u = (2*(u*v).re) • u := by
  have hz : star u * u = 0 := by rw [Quaternion.star_mul_self,h,Quaternion.coe_zero]
  calc
    u*v*u = (u*v+star (u*v))*u := by
      rw [add_mul,star_mul,mul_assoc (star v),hz,mul_zero,add_zero]
    _ = _ := by rw [Quaternion.self_add_star',Quaternion.coe_mul_eq_smul]

variable [IsDomain R]

theorem Reduced.one (h : Reduced u v) : Solid u v 1 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact one_ne_zero
  · rw [mul_one]
    exact h.realU
  · rw [mul_one]
    exact h.realV
  · rw [mul_one]
    exact h.cross
  · rw [mul_one]
    exact h.swap.cross

theorem Reduced.prepend (h : Reduced u v) (a : Solid u v z) :
    Solid u v (u*z) := by
  refine ⟨a.left,?_,a.rl,?_,?_⟩
  · rw [← mul_assoc,square h.normU,smul_mul_assoc,Quaternion.re_smul,smul_eq_mul]
    exact mul_ne_zero (mul_ne_zero h.two h.realU) a.left
  · rw [← mul_assoc v u z,← mul_assoc u (v*u),← mul_assoc u v u,
        triple h.normU,smul_mul_assoc,Quaternion.re_smul,smul_eq_mul]
    exact mul_ne_zero (mul_ne_zero h.two h.cross) a.left
  · rw [← mul_assoc u u z,square h.normU,smul_mul_assoc,mul_smul_comm,
        Quaternion.re_smul,smul_eq_mul]
    exact mul_ne_zero (mul_ne_zero h.two h.realU) a.rl

theorem Reduced.power (h : Reduced u v) (a : Solid u v z) (k : ℕ) :
    Solid u v (u^k*z) := by
  induction k with
  | zero => rwa [pow_zero,one_mul]
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact h.prepend ih

theorem Reduced.word (h : Reduced u v) (a b : ℕ) (w : List Bool) :
    Solid u v (product (u^a) (v^b) w) := by
  induction w with
  | nil => exact h.one
  | cons l w ih =>
    cases l
    · exact h.power ih a
    · exact (h.swap.power ih.swap b).swap

end ConjectureLab.Collatz.QuaternionDate
