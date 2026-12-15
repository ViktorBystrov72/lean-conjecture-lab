import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Scalar estimates for a pair of straight slab faces

These lemmas concern the moment calculation and the singleton
support comparison in FACE_PROFILES.md.
-/

namespace OrourkeSofa.FaceProfiles

theorem paired (C D x X Y w z : ℝ)
    (width : C+D = w) (mean : X-Y=z) :
    C-x*X+(D-1+x*Y) = w-1-x*z := by
  rw [← mean, ← width]
  ring

/-- A second difference at the center of an interval of twice
the mesh size dominates the mass of one mesh interval. -/
theorem triangle (a b s t h : ℝ) (len : b-a=h)
    (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    h ≤ max (2*h-|s-t|) 0 := by
  apply le_max_of_le_left
  have d : |s-t| ≤ h := by
    rw [abs_le]
    constructor <;> linarith only [len, hs.1, hs.2, ht.1, ht.2]
  linarith

theorem bounded_mass (m J h : ℝ)
    (pos : 0 < h) (size : 0 ≤ J) (S : ℝ)
    (cauchy : m^2 ≤ J*S) (avg : h*S ≤ 4*h^2*m) :
    m ≤ 4*J*h := by
  by_contra! bad
  have mp : 0 < m := lt_of_le_of_lt (by positivity) bad
  have a : S ≤ 4*h*m := by
    apply le_of_mul_le_mul_left _ pos
    linarith only [avg]
  nlinarith only [cauchy, mul_le_mul_of_nonneg_left a size, mul_lt_mul_of_pos_right bad mp]

/-- The gap between the two sides bounds the integral of the
squared distance of the density from its value at the last time. -/
theorem rigidity (s m M D : ℝ)
    (energy : s^2*m/2 ≤ M/2 + s^2*m/4 - D/2)
    (nn : 0 ≤ D) : s^2*m ≤ 2*M ∧ (s^2*m = 2*M → D = 0) := by
  constructor
  · linarith
  · intro h
    linarith

theorem unique_affine (p q r a b c d : ℝ)
    (positive : p*r-q^2 > 0)
    (first : p*a+q*b = p*c+q*d)
    (second : q*a+r*b = q*c+r*d) : a=c ∧ b=d := by
  have first' := congrArg (fun z => r*z) first
  have second' := congrArg (fun z => q*z) second
  have ha : (p*r-q^2)*(a-c) = 0 := by
    linarith only [first', second']
  have hb : (p*r-q^2)*(b-d) = 0 := by
    linarith only [congrArg (fun z => q*z) first, congrArg (fun z => p*z) second]
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left positive.ne'),
    sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left positive.ne')⟩

theorem vertex (s t δ η : ℝ) (d : 0 < 1/2+δ)
    (choice : (1+η)^2 ≤ 4*(1/2+δ)*(1/2-η)) :
    (1+η)*t*s-(1/2+δ)*t^2 ≤ (1/2-η)*s^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < 4*(1/2+δ) by positivity)
  linarith only [sq_nonneg (2*(1/2+δ)*t-(1+η)*s),
    mul_le_mul_of_nonneg_right choice (sq_nonneg s)]

#print axioms paired
#print axioms triangle
#print axioms bounded_mass
#print axioms rigidity
#print axioms unique_affine
#print axioms vertex

end OrourkeSofa.FaceProfiles
