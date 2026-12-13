module

public import ConjectureLab.Pack18.RowSupport
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A wall estimate and a bridge of length two in the same direction -/
@[expose] public section
namespace ConjectureLab.Pack18.Bridge
open ConjectureLab.PackingEndpoint Wall.Stone Angle
noncomputable section

def site (p : Pose) : Vec := (p.x,p.y)
def normal (p : Pose) : Vec := (C p.t,S p.t)
def invert (P : Vec) : Vec := (U-P.1,U-P.2)
def swap (P : Vec) : Vec := (P.2,P.1)

def InCone (r R : ℝ) (w : Vec) : Prop :=
  0 < w.1 ∧ 0 < w.2 ∧ r ≤ w.2/w.1 ∧ w.2/w.1 ≤ R

def Reaches (r R : ℝ) (P Q : Vec) : Prop :=
  ∃ w, InCone r R w ∧ dot w w = 1 ∧ 2 ≤ dot w (Q-P)

def Corner (L h v r R : ℝ) (P : Vec) : Prop := ∀ w, InCone r R w → Pays L h v w P

def Counts (a b : ℝ) : Prop := (a=3 ∧ b=4) ∨ (a=4 ∧ b=3)

variable {r R L h v j k : ℝ} {w P Q : Vec} {p : Pose}

theorem cone_swap (pos : 0 < r) (h : InCone r R w) : InCone (1/R) (1/r) (swap w) := by
  obtain ⟨a,b,c,d⟩ := h
  have hp := pos.trans_le (c.trans d)
  refine ⟨b,a,?_,?_⟩
  · rw [swap,div_le_div_iff₀ hp b]
    linarith only [(div_le_iff₀ a).mp d]
  · rw [swap,div_le_div_iff₀ b pos]
    linarith only [(le_div_iff₀ a).mp c]

theorem turn_corner (pos : 0 < r) (h0 : Corner L h v (1/R) (1/r) (swap P)) :
    Corner L v h r R P := by
  intro w hw
  have z := h0 _ (cone_swap pos hw)
  simp only [Pays,swap,dot] at z ⊢
  linarith only [z]

theorem lower (large : 4 < L) (sizes : Counts (h+j) (v+k))
    (first : Corner L h v r R P) (last : Corner L j k r R (invert Q))
    (cross : Reaches r R P Q) : H ≤ L := by
  obtain ⟨u,hu,n,b⟩ := cross
  have near := first _ hu
  have far := last _ hu
  have sum : 2 ≤ (L-(h+j))*u.1 + (L-(v+k))*u.2 := by
    simp only [Pays,dot,invert,margin,Prod.fst_sub,Prod.snd_sub] at near far b
    linarith only [near,far,b]
  rcases sizes with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y] at sum
  · exact side_from_support u n large sum
  · refine side_from_support (u.2,u.1) ?_ large ?_
    · simp only [dot] at n ⊢; linarith only [n]
    · dsimp; linarith only [sum]

def Axis (p : Pose) (u : Vec) : Prop :=
  dot u u = 1 ∧ ∀ z, p.dist z = max |dot u (z-site p)| |dot (quarter u) (z-site p)|

theorem native (p : Pose) : Axis p (normal p) := by
  constructor
  · simp only [dot,normal,← sq]
    exact unit _
  intro z
  simp only [Pose.dist,gauge,dot,normal,quarter,site,Prod.fst_sub,Prod.snd_sub]
  rw [show -S p.t*(z.1-p.x)+C p.t*(z.2-p.y) =
    C p.t*(z.2-p.y)-S p.t*(z.1-p.x) by ring]

theorem Axis.quarter_turn (h : Axis p w) : Axis p (quarter w) := by
  constructor
  · have u := h.1
    simp only [quarter,dot] at u ⊢
    linarith only [u]
  intro z
  rw [h.2,max_comm]
  have eq : dot (quarter (quarter w)) (z-site p) = -dot w (z-site p) := by
    simp only [quarter,dot]
    ring
  rw [eq,abs_neg]

def rotate (u : Vec) : Nat → Vec
  | 0 => u
  | n+1 => quarter (rotate u n)

theorem rotated (p : Pose) (n : Nat) : Axis p (rotate (normal p) n) := by
  induction n with
  | zero => exact native p
  | succ _ ih => exact ih.quarter_turn

theorem Axis.outside (ax : Axis p w) (out : 1/2 ≤ p.dist P) :
    ¬ (|dot w (P-site p)| < 1/2 ∧ |dot (quarter w) (P-site p)| < 1/2) := by
  rw [ax.2 P] at out
  exact fun h => out.not_gt (max_lt h.1 h.2)

end
end ConjectureLab.Pack18.Bridge
