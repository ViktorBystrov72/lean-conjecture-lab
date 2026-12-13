module

public import ConjectureLab.Pack18.FaceCheck
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing the near-horizontal frame of a tile -/
@[expose] public section
namespace ConjectureLab.Pack18.Guard
open Bridge Angle Wall

structure Foot where
  center : V
  axis : V
  deriving Inhabited

def Foot.Has (u : Foot) (p : Stone) := u.center.Has (p.x,p.y) ∧ u.axis.Has (p.c,p.s)

def Foot.ofPatch (b : Patch) : Foot :=
  if b.axis.x.lt b.axis.y then ⟨b.center,⟨b.axis.y,b.axis.x.neg⟩⟩ else ⟨b.center,b.axis⟩

def Foot.turn (b : Foot) : Foot := ⟨b.center.swap,⟨b.axis.x,b.axis.y.neg⟩⟩
def Foot.tip (b : Foot) : V :=
  ⟨b.center.x.plus ((b.axis.x.minus b.axis.y).times I.half),
    b.center.y.plus ((b.axis.x.plus b.axis.y).times I.half)⟩
def Foot.crossing (b : Foot) (w : I) :=
  b.axis.x.pos && (w.minus b.center.x).absolute.lt
    ((b.axis.x.minus b.axis.y.absolute).times I.half)
def Foot.level (b : Foot) (w : I) :=
  b.center.y.plus (((w.minus b.center.x).times b.axis.y).over b.axis.x)

structure Places (L : ℝ) (p : Pose) (s : Stone) : Prop where
  good : s.Valid L
  dist : ∀ z, s.dist z = p.dist z

variable {p q : Pose} {L ξ : ℝ} {a b : Stone} {s : Foot} {u : Patch} {w : I}

theorem Foot.Has.turn (h : s.Has a) : s.turn.Has a.turn :=
  ⟨⟨h.1.2,h.1.1⟩,h.2.1,h.2.2.neg⟩

theorem Foot.Has.tip (h : s.Has a) : s.tip.Has a.tip := by
  constructor
  · simpa only [Foot.tip,Stone.tip,div_eq_mul_inv,one_mul] using
      h.1.1.plus ((h.2.1.minus h.2.2).times I.has_half)
  · simpa only [Foot.tip,Stone.tip,div_eq_mul_inv,one_mul] using
      h.1.2.plus ((h.2.1.plus h.2.2).times I.has_half)

theorem Foot.Has.probe (h : s.Has a) (hw : w.Has ξ) (ok : s.crossing w) :
    a.across ξ ∧ (s.level w).Has (a.center ξ) := by
  obtain ⟨pos,test⟩ := Bool.and_eq_true_iff.mp ok
  have eq := (hw.minus h.1.1).absolute.lt ((h.2.1.minus h.2.2.absolute).times I.has_half) test
  refine ⟨?_,h.1.2.plus (((hw.minus h.1.1).times h.2.2).over h.2.1 pos)⟩
  simpa only [Stone.across,div_eq_mul_inv,one_mul] using eq

theorem Places.apart (hp : Places L p a) (hq : Places L q b)
    (dis : Disjoint p.openSquare q.openSquare) : Disjoint a.body b.body := by
  apply Set.disjoint_left.mpr
  intro z ha hb
  simp only [Stone.body,Set.mem_ofPred_eq,hp.dist,hq.dist] at ha hb
  have out := Set.disjoint_left.mp dis
  exact out (a:=z) ha hb

theorem Places.tip (hp : Places L p a) : p.dist a.tip ≤ 1/2 := by
  rw [← hp.dist]
  exact Stone.at_tip hp.good

theorem horizontal (h : Fits L p) (e : u.Has p) (ok : (Foot.ofPatch u).axis.x.pos) :
    ∃ a, Places L p a ∧ (Foot.ofPatch u).Has a := by
  obtain ⟨c,d⟩ := components h.chart
  unfold Foot.ofPatch at ok ⊢
  split at ok
  · rename_i flag
    simp only [flag,↓reduceIte]
    let a : Stone := ⟨p.x,p.y,S p.t,-C p.t⟩
    have hp : 0 < S p.t := e.axis.2.pos ok
    refine ⟨a,⟨⟨hp,?_,?_,?_⟩,?_⟩,e.center,e.axis.2,e.axis.1.neg⟩
    · dsimp only [a]; rw [neg_sq,add_comm,unit]
    · simpa only [a,abs_neg,abs_of_nonneg c,Pose.extent,add_comm (S p.t)] using h.x.1
    · simpa only [a,abs_neg,abs_of_nonneg c,Pose.extent,add_comm (S p.t)] using h.y.1
    · intro z
      dsimp only [a,Stone.dist,Pose.dist]
      rw [← spin_gauge (S p.t) (-C p.t),neg_neg]
  · rename_i flag
    simp only [flag]
    let a : Stone := ⟨p.x,p.y,C p.t,S p.t⟩
    have hp : 0 < C p.t := e.axis.1.pos ok
    exact ⟨a,⟨⟨hp,unit p.t,by simpa only [a,abs_of_nonneg d,Pose.extent] using h.x.1,
      by simpa only [a,abs_of_nonneg d,Pose.extent] using h.y.1⟩,fun _ => rfl⟩,e.center,e.axis⟩

end ConjectureLab.Pack18.Guard
