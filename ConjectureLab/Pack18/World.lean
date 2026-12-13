module

public import ConjectureLab.Pack18.Separation
public import ConjectureLab.Pack18.Scene
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separating axes in the coordinate system of the rack

Both the axes of the first square and those of the second are retained.
All inequalities are non-strict on the separating side.
-/

@[expose] public section
namespace ConjectureLab.Pack18
open Angle

namespace Angle

noncomputable def cosine (p q : ℝ) := C p*C q + S p*S q
noncomputable def sine (p q : ℝ) := C p*S q - S p*C q
noncomputable def spread (p q : ℝ) := |cosine p q| + |sine p q|
noncomputable def norm (t x y : ℝ) := gauge (C t) (S t) x y

theorem circle (p q : ℝ) : cosine p q ^ 2 + sine p q ^ 2 = 1 := by
  unfold cosine sine
  linear_combination (C q^2 + S q^2) * unit p + unit q

theorem spread_comm (p q : ℝ) : spread p q = spread q p := by
  unfold spread
  rw [show cosine p q = cosine q p by unfold cosine; ring,
    show sine p q = -sine q p by unfold sine; ring,abs_neg]

theorem one_le_spread (p q : ℝ) : 1 ≤ spread p q := by
  apply (sq_le_sq₀ zero_le_one (show 0 ≤ spread p q by unfold spread; positivity)).mp
  unfold spread
  rw [add_sq,sq_abs,sq_abs]
  linarith only [circle p q, mul_nonneg (abs_nonneg (cosine p q)) (abs_nonneg (sine p q))]

theorem norm_eq (t x y : ℝ) : norm t x y = max |u t x y| |v t x y| := by
  unfold norm gauge u v
  rw [show -S t*x+C t*y = C t*y-S t*x by ring]

theorem norm_neg (t x y : ℝ) : norm t (-x) (-y) = norm t x y := by
  unfold norm gauge
  rw [show C t*(-x)+S t*(-y) = -(C t*x+S t*y) by ring,
    show C t*(-y)-S t*(-x) = -(C t*y-S t*x) by ring,abs_neg,abs_neg]

theorem inverse (t x y : ℝ) :
    C t*u t x y - S t*v t x y = x ∧ S t*u t x y + C t*v t x y = y := by
  unfold u v
  constructor
  · linear_combination x * unit t
  · linear_combination y * unit t

theorem change (p q x y : ℝ) :
    cosine p q * u p x y + sine p q * v p x y = u q x y ∧
    sine p q * u p x y - cosine p q * v p x y = -v q x y := by
  unfold cosine sine u v
  constructor
  · linear_combination (C q*x+S q*y) * unit p
  · linear_combination (S q*x-C q*y) * unit p

end Angle

noncomputable def Pose.atLocal (p : Pose) (a b : ℝ) : Point :=
  (p.x+C p.t*a-S p.t*b, p.y+S p.t*a+C p.t*b)

theorem Pose.atLocal_dist (p : Pose) (a b : ℝ) :
    p.dist (p.atLocal a b) = max |a| |b| := by
  simp only [Pose.dist,Pose.atLocal,gauge]
  congr 2
  · linear_combination a * unit p.t
  · linear_combination b * unit p.t

theorem Pose.enclosed {p : Pose} {z : Point} (h : p.dist z ≤ 1/2) :
    ∃ a b, |a| ≤ 1/2 ∧ |b| ≤ 1/2 ∧ p.atLocal a b = z := by
  change Angle.norm p.t (z.1-p.x) (z.2-p.y) ≤ 1/2 at h
  rw [norm_eq,max_le_iff] at h
  obtain ⟨x,y⟩ := inverse p.t (z.1-p.x) (z.2-p.y)
  exact ⟨_,_,h.1,h.2,Prod.ext (by dsimp only [atLocal]; linarith only [x])
    (by dsimp only [atLocal]; linarith only [y])⟩

theorem Pose.separate {p q : Pose} (dis : Disjoint p.openSquare q.openSquare) :
    (1 + spread p.t q.t)/2 ≤ Angle.norm p.t (q.x-p.x) (q.y-p.y) ∨
    (1 + spread p.t q.t)/2 ≤ Angle.norm q.t (q.x-p.x) (q.y-p.y) := by
  let x := q.x-p.x
  let y := q.y-p.y
  have apart : ¬ Separation.meet (cosine p.t q.t) (sine p.t q.t) (u p.t x y) (v p.t x y) := by
    rintro ⟨r,s,a,b,hr,hs,ha,hb,ex,ey⟩
    obtain ⟨xx,yy⟩ := inverse p.t x y
    rw [ex,ey] at xx yy
    unfold cosine sine at xx yy
    dsimp only [x,y] at xx yy
    have same : p.atLocal r s = q.atLocal (-a) b := by
      apply Prod.ext <;> dsimp only [atLocal]
      · linear_combination xx - (a*C q.t+b*S q.t) * unit p.t
      · linear_combination yy - (a*S q.t-b*C q.t) * unit p.t
    refine Set.disjoint_left.mp dis (show p.atLocal r s ∈ p.openSquare from ?_) ?_
    · change p.dist (p.atLocal r s) < 1/2
      rwa [atLocal_dist,max_lt_iff,and_iff_right hr]
    · change q.dist (p.atLocal r s) < 1/2
      rw [same,atLocal_dist,abs_neg]
      exact max_lt ha hb
  obtain ⟨ex,ey⟩ := Angle.change p.t q.t x y
  have sep := Separation.separating_axis (circle p.t q.t) apart
  rw [ex,ey,abs_neg] at sep
  rw [norm_eq,norm_eq,le_max_iff,le_max_iff]
  simp only [spread,← add_assoc]
  exact (or_assoc).mpr sep

end ConjectureLab.Pack18
