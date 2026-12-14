module

public import ConjectureLab.CollatzCurveLine
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# A logarithm integral with algebraic endpoints

For a positive algebraic real a, evaluate every regular function
on the punctured line along exp(t log a). This gives a globally
smooth path. The single differential dX/X pulls back to log a dt.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CurveBounds

noncomputable section

open Polynomial

local notation "K" => algebraicClosure ℚ ℂ

def param (a t : ℝ) : ℂ := Real.exp (t * Real.log a)

theorem param_ne (a t : ℝ) : param a t ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

def path (a t : ℝ) : Line →ₐ[K] ℂ := point _ (param_ne a t)

theorem param_smooth (a : ℝ) : ContDiff ℝ 1 (param a) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_id.mul contDiff_const).exp

theorem path_smooth (a : ℝ) (f : Line) : ContDiff ℝ 1 (fun t => path a t f) := by
  obtain ⟨p,n,e⟩ := fraction f
  have r : (fun t => path a t f) =
      fun t => aeval (param a t) p * param a (-t) ^ n := by
    funext t
    rw [path,e,div_eq_mul_inv,← inv_pow,param,param,neg_mul,Real.exp_neg,Complex.ofReal_inv]
  rw [r]
  exact (((p.contDiff_aeval 1).restrict_scalars ℝ).comp (param_smooth a)).mul
    (((param_smooth a).comp contDiff_id.neg).pow n)

theorem point_algebraic (z : ℂ) (h : z ≠ 0) (m : z ∈ K) (f : Line) :
    point z h f ∈ K := by
  obtain ⟨p,n,e⟩ := fraction f
  rw [e]
  refine (K).div_mem ?_ ((K).pow_mem m n)
  clear e
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact (K).add_mem hp hq
  | monomial i a =>
    rw [aeval_monomial]
    exact (K).mul_mem a.property ((K).pow_mem m i)

theorem start (a : ℝ) (f : Line) : path a 0 f ∈ K := by
  apply point_algebraic
  simp [param]

theorem finish {a : ℝ} (pa : 0 < a) (ma : (a : ℂ) ∈ K) (f : Line) :
    path a 1 f ∈ K := by
  apply point_algebraic
  simpa only [param,one_mul,Real.exp_log pa] using ma

theorem pulled (a t : ℝ) :
    path a t recip * deriv (fun s => path a s coord) t = Real.log a := by
  have c : (fun s => path a s coord) = param a := funext fun s => point_coord _ _
  have der : HasDerivAt (param a) (param a t * Real.log a) t := by
    simpa only [param,id_eq,one_mul,Complex.ofReal_mul] using!
      (((hasDerivAt_id t).mul_const (Real.log a)).exp.ofReal_comp)
  rw [c,der.deriv,path,point_recip,inv_mul_cancel_left₀ (param_ne a t)]

theorem log_integral (a : ℝ) :
    (∫ t in (0 : ℝ)..1, path a t recip * deriv (fun s => path a s coord) t) =
      (Real.log a : ℂ) := by
  simp_rw [pulled]
  rw [intervalIntegral.integral_const,sub_zero,one_smul]

end
end CurveBounds
end ConjectureLab.Collatz
