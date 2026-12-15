import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Algebra of the two gate normals and the translated overlap in
PAIR_PROJECTION.md. Fubini and the finite cover are separate.
-/

namespace OrourkeSofa.PairProjection

theorem compulsory (A x f g u v : ℝ) (ax : 0 ≤ A*x)
    (balance : u*f+v*g = -A*x) (u0 : 0 < u) (vf : 0 ≤ v*g) :
    f ≤ 0 := by
  by_contra! h
  linarith [mul_pos u0 h]

theorem first_negative (f F b k K x : ℝ) (x0 : 0 ≤ x) (K0 : 0 < K)
    (b0 : 0 < b) (k0 : 0 < k) (balance : k*f+b*F = -K*x)
    (outer : F = 1) : f < 0 := by
  subst F
  by_contra! h
  linarith [mul_nonneg k0.le h, mul_nonneg K0.le x0]

theorem second_negative (f F b k K x : ℝ) (x0 : 0 < x) (K0 : 0 < K)
    (b0 : 0 < b) (k0 : 0 < k) (balance : k*f+b*F = -K*x)
    (br : 0 ≤ f) : F < 0 := by
  by_contra! h
  linarith [mul_nonneg k0.le br, mul_nonneg b0.le h, mul_pos K0 x0]

theorem cap (k c s d w : ℝ) (kn : 0 < k) (sn : 0 ≤ s)
    (ws : w ≤ 1) (unit : c^2+s^2=1) (unit' : k^2+d^2=1)
    (outer : 1 ≤ k*(c+s*w)) : 2*d^2 ≤ 1 := by
  have h : 1 ≤ k*(c+s) := by
    linarith only [outer, mul_nonneg (mul_nonneg kn.le sn) (sub_nonneg.mpr ws)]
  have h2 : (1:ℝ)^2 ≤ (k*(c+s))^2 := by nlinarith
  have cs : (c+s)^2 ≤ 2 := by nlinarith [sq_nonneg (c-s)]
  linarith only [unit', h2, mul_le_mul_of_nonneg_left cs (sq_nonneg k)]

theorem coordinates (a b c s d k x y u : ℝ)
    (unit : c^2+s^2=1) :
    let j := c*y+s*u
    let v := -s*y+c*u
    let f := -a*x+b*j
    let F := -d*x-k*j
    k*f+b*F = -(a*k+d*b)*x ∧ c*v = u-s*j := by
  dsimp
  constructor
  · ring
  · linarith only [congrArg (fun t : ℝ => t*u) unit]

theorem first_face (a b x j : ℝ) (unit : a^2+b^2=1)
    (top : -a*x+b*j=1) : b*(b*x+a*j)=x+a := by
  linarith only [congrArg (fun t : ℝ => t*x) unit, congrArg (fun t : ℝ => t*a) top]

theorem other_face (a b d k x j : ℝ)
    (top : -d*x-k*j=1) : k*(b*x+a*j)=(b*k-a*d)*x-a := by
  linarith only [congrArg (fun t : ℝ => t*a) top]

theorem shifts (a b s c p t d k : ℝ) (unit : c^2+s^2=1) :
    let dot := fun x y u : ℝ => -d*x-k*c*y-k*s*u
    dot (-a) (b*c) (b*s) = -(b*k-a*d) ∧
    dot (b*p) (a*p*c-t*s) (a*p*s+t*c) = -(a*k+d*b)*p ∧
    dot (b*t) (a*t*c+p*s) (a*t*s-p*c) = -(a*k+d*b)*t := by
  dsimp
  refine ⟨?_,?_,?_⟩
  · linarith only [congrArg (fun r : ℝ => b*k*r) unit]
  · linarith only [congrArg (fun r : ℝ => a*k*p*r) unit]
  · linarith only [congrArg (fun r : ℝ => a*k*t*r) unit]

theorem sectionBound (m r t : ℝ) (major : m ≤ r) : m ≤ t + max 0 (r-t) := by
  linarith [le_max_right 0 (r-t)]

theorem replace_upper (a lo hi c h y : ℝ)
    (co : lo ≤ c) (co' : c ≤ hi) (order : lo ≤ a)
    (bottom : -1 ≤ y) (top : y ≤ h) (h0 : 0 ≤ h) :
    a*y ≤ c*y + max 0 (hi-a)+h*(a-lo) := by
  rcases le_total c a with u|u
  · linarith [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr top),
      mul_nonneg (sub_nonneg.mpr co) h0,
      le_max_left 0 (hi-a)]
  · linarith [mul_nonneg (sub_nonneg.mpr u) (show 0 ≤ y+1 by linarith),
      le_max_right 0 (hi-a), mul_nonneg (sub_nonneg.mpr order)
      h0]

theorem replace_lower (a lo c y : ℝ) (co : lo ≤ c) (order : c ≤ a)
    (bottom : -1 ≤ y) : c*y-(a-lo) ≤ a*y := by
  linarith [mul_nonneg (sub_nonneg.mpr order) (show 0 ≤ y+1 by linarith)]

#print axioms compulsory
#print axioms first_negative
#print axioms second_negative
#print axioms cap
#print axioms coordinates
#print axioms first_face
#print axioms other_face
#print axioms shifts
#print axioms sectionBound
#print axioms replace_upper
#print axioms replace_lower

end OrourkeSofa.PairProjection
