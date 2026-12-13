module

public import ConjectureLab.Pack18.CornerCheck
public import ConjectureLab.Pack18.ChordCheck
import Mathlib.Tactic.Linarith

/-! # Checking a complete configuration of rows and two intervening tiles -/
@[expose] public section
namespace ConjectureLab.Pack18.Guard
open Bridge ConjectureLab.PackingEndpoint

def opposite (turned : Bool) : List Mirror :=
  if turned then [.flipX,.flipY,.swap] else [.flipX,.flipY]

def farBox (s : Station) (turned : Bool) := (if turned then s.box.swap else s.box).invert
def farX (s : Station) (turned : Bool) :=
  if turned then s.vertical.length+1 else s.horizontal.length+1
def farY (s : Station) (turned : Bool) :=
  if turned then s.horizontal.length+1 else s.vertical.length+1

def farCheck (s : Station) (turned : Bool) (l u : I) :=
  if turned then s.check u.recip l.recip else s.check l u

variable {L r R : ℝ} {l u : I} {t : Survey L} {s : Station}

theorem invert_invert (P : Vec) : invert (invert P) = P := by
  simp [invert]

theorem far_corner {turned : Bool} (seen : s.SeenAt (t.project (opposite turned)))
    (lo : l.Has r) (hi : u.Has R) (a : l.pos) (b : u.pos) (ok : farCheck s turned l u) :
    ∃ Q, (farBox s turned).Has Q ∧ (t.pose s.last.key).dist Q ≤ 1/2 ∧
      Corner L (farX s turned) (farY s turned) r R (invert Q) := by
  have fp := t.fits s.last.key seen.1.1
  cases turned with
  | false =>
    obtain ⟨p,hp,d,c⟩ := Station.checked seen lo hi (lo.pos a) ok
    refine ⟨invert p,hp.invert,?_,?_⟩
    · rw [← project_dist (opposite false) fp]
      change (projectPose _ _).dist (invert (invert p)) ≤ 1/2
      rw [invert_invert]
      exact d
    · rw [invert_invert]
      simpa only [farX,farY,Bool.false_eq_true,↓reduceIte,Nat.cast_add,Nat.cast_one] using c
  | true =>
    obtain ⟨p,hp,d,c⟩ := Station.checked seen (hi.recip b) (lo.recip a)
      (one_div_pos.mpr (hi.pos b)) ok
    refine ⟨invert (swap p),hp.swap.invert,?_,?_⟩
    · rw [← project_dist (opposite true) fp]
      change (projectPose _ _).dist (swap (invert (invert (swap p)))) ≤ 1/2
      rw [invert_invert]
      exact d
    · rw [invert_invert]
      apply turn_corner (lo.pos a)
      simpa only [swap,farX,farY,↓reduceIte,Nat.cast_add,Nat.cast_one,Prod.mk.eta] using c

inductive Route where
  | chord
  | faces (F G : Profile)

def Route.check (P Q : V) (l u : I) (f g : Cloud) : Route → Bool
  | .chord => (Q.minus P).cone l u && f.data.all (chordTest P Q) && g.data.all (chordTest P Q)
  | .faces F G => f.data.all (checkLeft l u P F G) && g.data.all (checkRight l u Q F G)

theorem Route.sound {A B : V} {P Q : Vec} {f g : Cloud} {route : Route}
    (lo : l.Has r) (hi : u.Has R) (hp : A.Has P) (hq : B.Has Q)
    (a : Seen t f) (b : Seen t g) (ne : f.key ≠ g.key)
    (pf : 1/2 ≤ (t.pose f.key).dist P) (qf : 1/2 ≤ (t.pose f.key).dist Q)
    (pg : 1/2 ≤ (t.pose g.key).dist P) (qg : 1/2 ≤ (t.pose g.key).dist Q)
    (ok : route.check A B l u f g) : Reaches r R P Q := by
  cases route with
  | chord =>
    simp only [check,Bool.and_eq_true] at ok
    obtain ⟨_,x⟩ := chord_sound hp hq a.2 ok.1.2
    obtain ⟨_,y⟩ := chord_sound hp hq b.2 ok.2
    exact two_chords ((hq.minus hp).cone lo hi ok.1.1) x y pf qf pg qg (a.dis b ne)
  | faces F G =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp ok
    exact faces_reach (faces_ok lo hi hp hq a.2 b.2 x y)
      (t.fits _ a.1).chart.1 (t.fits _ b.1).chart.1 pf qg (a.dis b ne)

structure Span where
  first : Station
  last : Station
  turned : Bool
  f : Cloud
  g : Cloud
  low : Int
  high : Int
  route : Route

namespace Span

def Observations (z : Span) (t : Survey L) :=
  z.first.SeenAt t ∧ z.last.SeenAt (t.project (opposite z.turned)) ∧ Seen t z.f ∧ Seen t z.g

def sizes (z : Span) :=
  let x := z.first.horizontal.length+1 + farX z.last z.turned
  let y := z.first.vertical.length+1 + farY z.last z.turned
  (x == 3 && y == 4) || (x == 4 && y == 3)

def distinct (z : Span) :=
  decide (z.f.key ≠ z.g.key ∧ z.first.last.key ≠ z.f.key ∧ z.first.last.key ≠ z.g.key ∧
    z.last.last.key ≠ z.f.key ∧ z.last.last.key ≠ z.g.key)

def check (z : Span) :=
  let l := tick z.low
  let u := tick z.high
  z.sizes && z.distinct && l.pos && u.pos && z.first.check l u &&
    farCheck z.last z.turned l u && z.route.check z.first.box (farBox z.last z.turned) l u z.f z.g

theorem size_ok {z : Span} (ok : z.sizes) :
    Counts (z.first.horizontal.length+1+(farX z.last z.turned:ℝ))
      (z.first.vertical.length+1+(farY z.last z.turned:ℝ)) := by
  simp only [sizes,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  unfold Counts
  exact_mod_cast ok

theorem sound {z : Span} (large : 4 < L) (seen : z.Observations t) (ok : z.check) : H ≤ L := by
  obtain ⟨a,b,f,g⟩ := seen
  simp only [check,Bool.and_eq_true,distinct,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨cnt,ne⟩,l⟩,u⟩,left⟩,right⟩,test⟩ := ok
  obtain ⟨fg,af,ag,bf,bg⟩ := ne
  have lo := tick_has z.low
  have hi := tick_has z.high
  obtain ⟨P,hp,dp,cp⟩ := Station.checked a lo hi (lo.pos l) left
  obtain ⟨Q,hq,dq,cq⟩ := far_corner b lo hi l u right
  have reach := Route.sound lo hi hp hq f g fg
    (Pose.outside (a.1.dis f af) dp) (Pose.outside (t.apart _ b.1.1 _ f.1 bf) dq)
    (Pose.outside (a.1.dis g ag) dp) (Pose.outside (t.apart _ b.1.1 _ g.1 bg) dq) test
  exact Bridge.lower large (size_ok cnt) cp cq reach

end Span
end ConjectureLab.Pack18.Guard
