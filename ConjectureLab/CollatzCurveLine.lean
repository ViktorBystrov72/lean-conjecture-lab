module

public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Analysis.Complex.Basic

/-!
# The punctured affine line as a smooth curve

Use the localization of the polynomial ring at the powers of X.
The rank condition follows from base change for differentials
and the single generator dX on the affine line.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CurveBounds

noncomputable section

open KaehlerDifferential Polynomial

local notation "K" => algebraicClosure ℚ ℂ

abbrev Line := Localization.Away (X : K[X])

theorem smooth_line : Algebra.Smooth K Line := by
  have : Algebra.Smooth K K[X] := ⟨inferInstance,inferInstance⟩
  have : Algebra.Smooth K[X] Line := Algebra.Smooth.of_isLocalization_Away (X : K[X])
  exact Algebra.Smooth.comp K K[X] Line

theorem rank_line : Module.rankAtStalk (R := Line) Ω[Line⁄K] = 1 := by
  let e := polynomialEquiv K
  have : Module.Free K[X] Ω[K[X]⁄K] := Module.Free.of_equiv e.symm
  have : Module.Finite K[X] Ω[K[X]⁄K] := Module.Finite.equiv e.symm
  have base := isBaseChange_of_formallyEtale K K[X] Line
  funext p
  rw [Module.rankAtStalk_isBaseChange base,Module.rankAtStalk_eq_of_equiv e,
    Module.rankAtStalk_self]
  rfl

def coord : Line := algebraMap K[X] Line X

def recip : Line := IsLocalization.Away.invSelf (X : K[X])

theorem coord_recip : coord * recip = 1 :=
  IsLocalization.Away.mul_invSelf (X : K[X])

def point (z : ℂ) (h : z ≠ 0) : Line →ₐ[K] ℂ :=
  IsLocalization.Away.liftAlgHom (X : K[X]) (f := aeval z)
    (by rw [aeval_X]; exact isUnit_iff_ne_zero.mpr h)

theorem point_poly (z : ℂ) (h : z ≠ 0) (p : K[X]) :
    point z h (algebraMap K[X] Line p) = aeval z p := by
  rw [point,IsLocalization.Away.liftAlgHom_apply,IsLocalization.Away.lift_eq]
  rfl

theorem point_coord (z : ℂ) (h : z ≠ 0) : point z h coord = z := by
  rw [coord,point_poly,aeval_X]

theorem point_recip (z : ℂ) (h : z ≠ 0) : point z h recip = z⁻¹ := by
  apply mul_left_cancel₀ h
  calc
    _ = point z h (coord * recip) := by rw [map_mul,point_coord]
    _ = _ := by rw [coord_recip,map_one,mul_inv_cancel₀ h]

theorem fraction (f : Line) :
    ∃ (p : K[X]) (n : ℕ), ∀ (z : ℂ) (h : z ≠ 0),
      point z h f = aeval z p / z^n := by
  obtain ⟨n,p,e⟩ := IsLocalization.Away.surj (X : K[X]) f
  refine ⟨p,n,fun z h => (eq_div_iff (pow_ne_zero n h)).mpr ?_⟩
  have a := congrArg (point z h) e
  rwa [map_mul,map_pow,point_poly,aeval_X,point_poly] at a

end
end CurveBounds
end ConjectureLab.Collatz
