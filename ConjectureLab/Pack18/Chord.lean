module

public import ConjectureLab.Pack18.Bridge
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Two full chords force a bridge of length at least two

If the segment were shorter, its midpoint would belong to both open tiles.
The transverse test is strict, so no endpoint convention is needed.
-/
@[expose] public section
namespace ConjectureLab.Pack18.Bridge
open ConjectureLab.PackingEndpoint
noncomputable section

def det (u v : Vec) : ℝ := u.1*v.2-u.2*v.1
def mid (P Q : Vec) : Vec := ((P.1+Q.1)/2,(P.2+Q.2)/2)

structure Crosses (P Q : Vec) (p : Pose) (w : Vec) : Prop where
  frame : Axis p w
  strip : |dot (quarter w) (Q-P)| + 2*|det (Q-P) (P-site p)| < dot w (Q-P)
  first : dot w (P-site p) < 1/2
  last : -(1/2) < dot w (Q-site p)

variable {P Q w u v : Vec} {p q : Pose} {r R : ℝ}

theorem coords_det (hw : dot w w = 1) (D z : Vec) :
    dot w D * dot (quarter w) z = det D z + dot (quarter w) D * dot w z := by
  simp only [dot,quarter,det] at hw ⊢
  linear_combination (D.1*z.2-D.2*z.1)*hw

theorem span_det (P Q Z : Vec) : det (Q-P) (Q-Z) = det (Q-P) (P-Z) := by
  simp only [det,Prod.fst_sub,Prod.snd_sub]
  ring

theorem dot_add_span (w P Q Z : Vec) : dot w (Q-Z) = dot w (Q-P) + dot w (P-Z) := by
  simp only [dot,Prod.fst_sub,Prod.snd_sub]
  ring

theorem small_component (hw : dot w w = 1) (short : dot u u < 4) : dot w u < 2 := by
  have t : (dot w u)^2 + (det w u)^2 = dot u u := by
    simp only [dot,det] at hw ⊢
    linear_combination (u.1*u.1+u.2*u.2)*hw
  nlinarith only [sq_nonneg (det w u),t,short]

theorem Crosses.middle (h : Crosses P Q p w)
    (a : 1/2 ≤ p.dist P) (b : 1/2 ≤ p.dist Q) (short : dot (Q-P) (Q-P) < 4) :
    mid P Q ∈ p.openSquare := by
  have hp := coords_det h.frame.1 (Q-P) (P-site p)
  have hq := coords_det h.frame.1 (Q-P) (Q-site p)
  rw [span_det] at hq
  obtain ⟨lo,hi⟩ := crosses_both_faces h.strip hp hq
    (h.frame.outside a) (h.frame.outside b) h.first h.last
  have small := small_component h.frame.1 short
  have along : dot w (mid P Q-site p) = (dot w (P-site p)+dot w (Q-site p))/2 := by
    simp only [mid,dot,Prod.fst_sub,Prod.snd_sub]
    ring
  have center : |dot w (mid P Q-site p)| < 1/2 := by
    rw [along,abs_lt]
    have eq := dot_add_span w P Q (site p)
    constructor <;> linarith only [eq,lo,hi,small]
  have line := coords_det h.frame.1 (Q-P) (mid P Q-site p)
  rw [show det (Q-P) (mid P Q-site p) = det (Q-P) (P-site p) by
    simp only [det,mid,Prod.fst_sub,Prod.snd_sub]; ring] at line
  change p.dist _ < 1/2
  rw [h.frame.2]
  exact max_lt center (inside_chord_strip h.strip line center.le)

theorem direction (h : InCone r R w) (h2 : 4 ≤ dot w w) :
    ∃ u, InCone r R u ∧ dot u u = 1 ∧ 2 ≤ dot u w := by
  let t := Real.sqrt (dot w w)
  have pos : 0 < t := Real.sqrt_pos.mpr (by linarith only [h2])
  have sq : t^2 = dot w w := Real.sq_sqrt (by linarith only [h2])
  have big : 2 ≤ t := by nlinarith only [pos,sq,h2]
  refine ⟨(w.1/t,w.2/t),?_,?_,?_⟩
  · refine ⟨div_pos h.1 pos,div_pos h.2.1 pos,?_⟩
    dsimp
    rw [div_div_div_cancel_right₀ pos.ne']
    exact h.2.2
  · simp only [dot] at sq ⊢
    field_simp
    linarith only [sq]
  · simp only [dot] at sq ⊢
    field_simp
    nlinarith only [sq,mul_le_mul_of_nonneg_right big pos.le]

theorem two_chords (cone : InCone r R (Q-P)) (f : Crosses P Q p u) (g : Crosses P Q q v)
    (pf : 1/2 ≤ p.dist P) (qf : 1/2 ≤ p.dist Q) (pg : 1/2 ≤ q.dist P) (qg : 1/2 ≤ q.dist Q)
    (dis : Disjoint p.openSquare q.openSquare) : Reaches r R P Q := by
  apply direction cone
  by_contra! short
  exact Set.disjoint_left.mp dis (f.middle pf qf short) (g.middle pg qg short)

end
end ConjectureLab.Pack18.Bridge
