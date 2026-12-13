module

public import ConjectureLab.Pack18.World
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Boundary contact between squares with disjoint interiors -/
@[expose] public section
namespace ConjectureLab.Pack18

namespace Angle

theorem triangle (p x y X Y : ℝ) :
    norm p (x+X) (y+Y) ≤ norm p x y + norm p X Y := by
  rw [norm_eq,norm_eq,norm_eq]
  have a : u p (x+X) (y+Y) = u p x y + u p X Y := by unfold u; ring
  have b : v p (x+X) (y+Y) = v p x y + v p X Y := by unfold v; ring
  rw [a,b,max_le_iff]
  exact ⟨(abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)),
    (abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))⟩

theorem comparison (p q x y : ℝ) : norm p x y ≤ spread p q * norm q x y := by
  obtain ⟨a,b⟩ := change q p x y
  rw [spread_comm p q,norm_eq,norm_eq,← a,← abs_neg (v p _ _),← b,max_le_iff,spread,add_mul]
  constructor
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
  · apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))

end Angle

open Angle
variable {p q : Pose} {z : Point}

theorem Pose.gap (p q : Pose) (z : Point) :
    Angle.norm p.t (q.x-p.x) (q.y-p.y) ≤ p.dist z + spread p.t q.t * q.dist z := by
  rw [show q.x-p.x = z.1-p.x+ -(z.1-q.x) by ring,
    show q.y-p.y = z.2-p.y+ -(z.2-q.y) by ring]
  refine (triangle _ _ _ _ _).trans (add_le_add le_rfl ?_)
  rw [norm_neg]
  exact comparison _ _ _ _

/-- Even the boundary of the first tile cannot meet the open second tile. -/
theorem Pose.outside (dis : Disjoint p.openSquare q.openSquare)
    (inside : p.dist z ≤ 1/2) : 1/2 ≤ q.dist z := by
  by_contra! bad
  rcases Pose.separate dis with h|h
  · have pos := lt_of_lt_of_le zero_lt_one (one_le_spread p.t q.t)
    linarith only [inside,h,p.gap q z,mul_lt_mul_of_pos_left bad pos]
  · have pos := (zero_le_one.trans (one_le_spread q.t p.t))
    have r := q.gap p z
    rw [spread_comm p.t q.t] at h
    rw [← neg_sub p.x,← neg_sub p.y,norm_neg] at h
    linarith only [bad,h,r,mul_le_mul_of_nonneg_left inside pos]

end ConjectureLab.Pack18
