module

public import ConjectureLab.Pack18.Bridge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Eliminating the transverse and backward separating axes -/
@[expose] public section
namespace ConjectureLab.Pack18.Bridge
open Angle ConjectureLab.PackingEndpoint SignType
noncomputable section

def Front (w d : Vec) : Prop := 1/2 ≤ dot w d ∨
    (-(1/2) < dot w d ∧ |dot (quarter w) d| < 1/2)

def Forward (w d : Vec) : Prop := |dot (quarter w) d| < 1 ∧ -1 < dot w d

def halfDiff (t m : ℝ) := (t-m)/(1+t*m)

def Tilt (diff z : ℝ) :=
  (0 < diff → diff ≤ 1/2+z) ∧ (diff < 0 → -diff ≤ 1/2-z)

structure Faces (r R : ℝ) (P Q : Vec) (p q : Pose) : Prop where
  first : InCone r R (normal p)
  last : InCone r R (normal q)
  front : Front (normal p) (site p-P)
  back : Front (normal q) (Q-site q)
  u : Forward (normal p) (site q-site p)
  v : Forward (normal q) (site q-site p)
  armQ : Tilt (halfDiff p.t q.t) (dot (quarter (normal q)) (Q-site q))
  armP : Tilt (halfDiff p.t q.t) (-dot (quarter (normal p)) (site p-P))

variable {r R : ℝ} {P Q x w : Vec} {p q : Pose} {c s z : ℝ}

theorem Front.bound (h : Front w x) (out : 1/2 ≤ max |dot w x| |dot (quarter w) x|) :
    1/2 ≤ dot w x := by
  rcases h with a | ⟨a,b⟩
  · exact a
  by_contra! neg
  exact out.not_gt (max_lt (abs_lt.mpr ⟨a,neg⟩) b)

theorem reverse_out (h : 1/2 ≤ p.dist P) :
    1/2 ≤ max |dot (normal p) (site p-P)| |dot (quarter (normal p)) (site p-P)| := by
  rw [(native p).2] at h
  have rev (u : Vec) : dot u (site p-P) = -dot u (P-site p) := by
    simp only [dot,Prod.fst_sub,Prod.snd_sub]
    ring
  rwa [rev,rev,abs_neg,abs_neg]

theorem Forward.bound {d : ℝ} (h : Forward w x) (big : 1 ≤ d)
    (out : d ≤ max |dot w x| |dot (quarter w) x|) : d ≤ dot w x := by
  rcases le_max_iff.mp out with along|across
  · rcases le_total 0 (dot w x) with yes|no
    · rwa [abs_of_nonneg yes] at along
    · rw [abs_of_nonpos no] at along; linarith only [along,big,h.2]
  · exact False.elim (h.1.not_ge (big.trans across))

theorem difference (hp : 0 ≤ p.t) (hq : 0 ≤ q.t) :
    dot (normal p) (quarter (normal q))/(1+dot (normal p) (normal q)) = halfDiff p.t q.t := by
  have h : 0 < 1+p.t*q.t := by positivity
  have a : 0 < 1+p.t^2 := by positivity
  have b : 0 < 1+q.t^2 := by positivity
  have e : 1+dot (normal p) (normal q) =
      2*(1+p.t*q.t)^2/((1+p.t^2)*(1+q.t^2)) := by
    simp only [dot,normal,C,S]
    field_simp
    ring
  have pos : 0 < 1+dot (normal p) (normal q) := by rw [e]; positivity
  apply (div_eq_div_iff pos.ne' h.ne').mpr
  simp only [dot,quarter,normal,C,S]
  field_simp
  ring

theorem Tilt.bound (h : Tilt (s/(1+c)) z) (pos : 0 < c) (ne : s ≠ 0) :
    |s|/(1+c) ≤ 1/2+(sign s:ℝ)*z := by
  have hp : 0 < 1+c := by linarith
  rcases lt_or_gt_of_ne ne with neg|yes
  · have b := h.2 (div_neg_of_neg_of_pos neg hp)
    rw [abs_of_neg neg,neg_div,sign_neg neg]
    simpa [add_comm] using b
  · have b := h.1 (div_pos yes hp)
    rw [abs_of_pos yes,sign_pos yes]
    simpa using b

theorem faces_reach (h : Faces r R P Q p q) (hp : 0 ≤ p.t) (hq : 0 ≤ q.t)
    (outP : 1/2 ≤ p.dist P) (outQ : 1/2 ≤ q.dist Q)
    (dis : Disjoint p.openSquare q.openSquare) : Reaches r R P Q := by
  let a := normal p
  let b := normal q
  have pos : 0 < dot a b := add_pos (mul_pos h.first.1 h.last.1)
    (mul_pos h.first.2.1 h.last.2.1)
  have front := h.front.bound (reverse_out outP)
  rw [(native q).2] at outQ
  have back := h.back.bound outQ
  have eq : spread p.t q.t = dot a b + |dot a (quarter b)| := by
    rw [spread,abs_of_pos (show 0 < cosine p.t q.t from pos)]
    congr 1
    rw [show dot a (quarter b) = -sine p.t q.t by simp only [a,b,dot,normal,quarter,sine]; ring,abs_neg]
  have sep := Pose.separate dis
  have big : 1 ≤ (1+spread p.t q.t)/2 := by linarith only [one_le_spread p.t q.t]
  rw [norm_eq,norm_eq] at sep
  have choice : (1+spread p.t q.t)/2 ≤ dot a (site q-site p) ∨
      (1+spread p.t q.t)/2 ≤ dot b (site q-site p) := by
    exact sep.imp (h.u.bound big) (h.v.bound big)
  rw [eq,← add_assoc] at choice
  have x := h.armQ
  have y := h.armP
  rw [← difference hp hq] at x y
  rcases choice with u|v
  · exact ⟨a,h.first,(native p).1,first_face_bridge (native p).1 (native q).1 pos
      front back u (x.bound pos)⟩
  · refine ⟨b,h.last,(native q).1,second_face_bridge (native p).1 (native q).1 pos
      front back v ?_⟩
    intro ne
    simpa only [mul_neg,sub_eq_add_neg] using y.bound pos ne

end
end ConjectureLab.Pack18.Bridge
