import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Scalar reductions for the line-length bounds in FIBER_TAIL.md.
The section integrals and the interval cover are separate.
-/

namespace OrourkeSofa.FiberTail

theorem diagonalOrder {x y z : ℝ} (unit : x*x+y*y+z*z=1)
    (cy : y*y < 1/3) (cz : z*z < 1/3) : y*y < x*x := by
  linarith

theorem lineLength {l p t : ℝ} (hl : 0 ≤ l) (h : p*p+t*t=1)
    (hp : p*p*(l*l) ≤ 1) (ht : t*t*(l*l) ≤ 8) : l ≤ 3 := by
  have : l*l ≤ 9 := calc
    l*l = (p*p+t*t)*(l*l) := by rw [h, one_mul]
    _ ≤ 9 := by linarith
  nlinarith

theorem opposite {l p t : ℝ} (h : p*p+t*t=1)
    (hp : p*p*(l*l) ≤ 1) (ht : t*t*(l*l) ≤ 2) : l*l ≤ 3 := by
  calc
    l*l = (p*p+t*t)*(l*l) := by rw [h, one_mul]
    _ ≤ 3 := by linarith

theorem interval {c w b x : ℝ} :
    (x < w ∧ x < 2*b ∧ x-w/2-b < c ∧ c < b+w/2-x) ↔
    (x < w ∧ x < 2*b ∧ x < c+w/2+b ∧ x < b-c+w/2) := by
  constructor <;> intro h <;> rcases h with ⟨h1,h2,h3,h4⟩ <;>
    exact ⟨h1,h2,by linarith,by linarith⟩

theorem lowerStrip {j a w e : ℝ} (hw : e < w) :
    (e < 2*(j+a) ∧ e < w) ↔ -(4*a-e)/2 < j-a := by
  constructor
  · rintro ⟨h1,_⟩
    linarith
  · intro h1
    exact ⟨by linarith,hw⟩

theorem upperStrip {j a w e : ℝ} (ha : e < 4*a) :
    (e + 2*(j-a) < 2*(j+a) ∧ e + 2*(j-a) < w) ↔ j-a < (w-e)/2 := by
  constructor
  · rintro ⟨_,h1⟩
    linarith
  · intro h1
    constructor <;> linarith

theorem lowerWidth (j a w e : ℝ) :
    w+2*(j+a)-2*e = (4*a-e)+(w-e)+2*(j-a) := by ring

theorem upperWidth (j a w e : ℝ) :
    w+2*(j+a)-2*(e+2*(j-a)) = (4*a-e)+(w-e)-2*(j-a) := by ring

theorem trapezoids (k h : ℝ) :
    k/2 * (h+(k+h))/2 + h/2 * (k+(k+h))/2 =
      (k*k+4*k*h+h*h)/4 := by ring

theorem densityPolynomial (k h s : ℝ) :
    (k-s)*(k-s)+4*(k-s)*(h-s)+(h-s)*(h-s) =
      k*k+4*k*h+h*h-6*(k+h)*s+6*s^2 := by ring

theorem primitive (k h s : ℝ) (hs : s=k ∨ s=h) :
    (k*k+4*k*h+h*h)*s-3*(k+h)*s^2+2*s^3 = k*h*(k+h) := by
  rcases hs with h1|h1 <;> rw [h1] <;> ring

theorem cancelPitch {p t L k h : ℝ} (rel : p*h=t*(1-p*L)) :
    p*(k*h*(k+h)) = t*((1-p*L)*k*(k+h)) := by
  calc
    _ = p*h*k*(k+h) := by ring
    _ = _ := by rw [rel]; ring

theorem tailCharge {l L v : ℝ} (h : l ≤ v) :
    l ≤ min v L + max (l-L) 0 := by
  rcases le_total v L with h1|h1
  · rw [min_eq_left h1]
    linarith [le_max_right (l-L) 0]
  · rw [min_eq_right h1]
    linarith [le_max_left (l-L) 0]

#print axioms diagonalOrder
#print axioms lineLength
#print axioms opposite
#print axioms interval
#print axioms lowerStrip
#print axioms upperStrip
#print axioms lowerWidth
#print axioms upperWidth
#print axioms trapezoids
#print axioms densityPolynomial
#print axioms primitive
#print axioms cancelPitch
#print axioms tailCharge

end OrourkeSofa.FiberTail
