module

public import ConjectureLab.Pack18.RangeVec
public import ConjectureLab.Pack18.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A rectangle and a closed arc of side normals -/
@[expose] public section
namespace ConjectureLab.Pack18.Guard
open ConjectureLab.PackingEndpoint Angle Bridge Clip

structure Patch where
  center : V
  axis : V
  param : I
  start : V
  stop : V
  deriving Inhabited

def Arc (a b : V) (w : Vec) :=
  ∃ (u v : Vec) (l r : ℝ), a.Has u ∧ b.Has v ∧ 0 ≤ l ∧ 0 ≤ r ∧ 1 ≤ l+r ∧
    w.1 = l*u.1+r*v.1 ∧ w.2 = l*u.2+r*v.2

structure Patch.Has (b : Patch) (p : Pose) : Prop where
  center : b.center.Has (site p)
  axis : b.axis.Has (normal p)
  param : b.param.Has p.t
  arc : Arc b.start b.stop (normal p)

namespace Patch

def endAxis (K i : Nat) : V :=
  ⟨I.fix (A K i) (Q K i),I.fix (B K i) (Q K i)⟩

def ofSlab (K : Nat) (b : Slab) : Patch :=
  let c := b.rect
  let a := endAxis K b.lo
  let z := endAxis K b.hi
  ⟨⟨⟨c.x,c.X,D⟩,⟨c.y,c.Y,D⟩⟩,⟨z.x.hull a.x,a.y.hull z.y⟩,
    ⟨b.lo,b.hi,K⟩,a,z⟩

variable {K i : Nat} {p : Pose} {b : Slab}

theorem monotone {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (h : x ≤ y) :
    C y ≤ C x ∧ S x ≤ S y := by
  have a : 0 < 1+x^2 := by positivity
  have d : 0 < 1+y^2 := by positivity
  have b : 0 ≤ 1-x*y := sub_nonneg.mpr (by nlinarith only [hx,h,hy])
  constructor
  · rw [C,C,div_le_div_iff₀ d a]
    nlinarith only [hx,h]
  · rw [S,S,div_le_div_iff₀ a d]
    linarith only [mul_nonneg (sub_nonneg.mpr h) b]

theorem endAxis_ok (hk : 0 < K) (hi : i ≤ K) :
    (endAxis K i).Has (C (t K i),S (t K i)) := by
  simp only [endAxis,V.Has,I.Has,I.fix,Int.cast_natCast,c_exact hk hi,s_exact hk,
    le_refl,and_self,and_true]
  exact qpos hk i

theorem ofSlab_sound (h : b.holds K p) : (ofSlab K b).Has p := by
  obtain ⟨ord,up,inb,rect⟩ := h
  have hk : 0 < K := by omega
  have pos : 0 < (K:ℝ) := by exact_mod_cast hk
  have top : t K b.hi ≤ 1 := (tle hk up).trans (ttop hk).le
  have l := endAxis_ok hk (ord.le.trans up)
  have r := endAxis_ok hk up
  have f := monotone (tnonneg K b.lo) (inb.2.trans top) inb.1
  have g := monotone ((tnonneg K b.lo).trans inb.1) top inb.2
  constructor
  · simp only [ofSlab,site,V.Has,I.Has,Int.cast_natCast]
    exact ⟨⟨Dpos,rect.1,rect.2.1⟩,⟨Dpos,rect.2.2.1,rect.2.2.2⟩⟩
  · exact ⟨r.1.hull l.1 g.1 f.1,l.2.hull r.2 f.2 g.2⟩
  · have low := (div_le_iff₀ pos).mp inb.1
    have high := (le_div_iff₀ pos).mp inb.2
    simp only [ofSlab,I.Has,Int.cast_natCast]
    rw [mul_comm]
    exact ⟨pos,low,high⟩
  · obtain ⟨d,e,hd,he,c,s,ge,_⟩ := interpolation (tnonneg K b.lo) (tlt hk ord) inb
    exact ⟨_,_,d,e,l,r,hd,he,ge,c,s⟩

end Patch
end ConjectureLab.Pack18.Guard
