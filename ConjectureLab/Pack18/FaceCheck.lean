module

public import ConjectureLab.Pack18.Tilt

/-!
# Checking the two native faces on enclosures

The opposite tile may provide a coarser list of center boxes for the
transverse test. Its extreme parameters suffice for both signed tilt bounds.
-/
@[expose] public section
namespace ConjectureLab.Pack18.Guard
open Bridge ConjectureLab.PackingEndpoint

structure Profile where
  param : I
  centers : List V

def Profile.accept (s : Profile) (b : Patch) :=
  b.param.subset s.param && s.centers.any (b.center.subset ·)

def Profile.Has (s : Profile) (p : Pose) :=
  s.param.Has p.t ∧ ∃ u ∈ s.centers, u.Has (site p)

theorem Profile.sound {s : Profile} {b : Patch} {p : Pose} (h : b.Has p) (test : s.accept b) :
    s.Has p := by
  obtain ⟨a,v⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨u,hu,ok⟩ := List.any_eq_true.mp v
  exact ⟨h.param.subset a,u,hu,h.center.subset ok⟩

def checkLeft (l r : I) (P : V) (F G : Profile) (a : Patch) : Bool :=
  let d := a.center.minus P
  F.accept a && a.axis.cone l r && front a.axis d &&
    tilt a.param G.param (a.axis.perp.scalar d).neg &&
    G.centers.all fun v => forward a.axis (v.minus a.center)

def checkRight (l r : I) (Q : V) (F G : Profile) (a : Patch) : Bool :=
  let d := Q.minus a.center
  G.accept a && a.axis.cone l r && front a.axis d &&
    tilt F.param a.param (a.axis.perp.scalar d) &&
    F.centers.all fun v => forward a.axis (a.center.minus v)

def Among (ps : List Patch) (p : Pose) := ∃ b ∈ ps, b.Has p

theorem Among.select {ps : List Patch} {p : Pose} {f : Patch → Bool}
    (h : Among ps p) (test : ps.all f) : ∃ b, b.Has p ∧ f b := by
  obtain ⟨a,ha,ok⟩ := h
  exact ⟨a,ok,List.all_eq_true.mp test a ha⟩

theorem faces_ok {l r : I} {a b : ℝ} {A B : V} {P Q : Vec} {F G : Profile}
    {fp gp : List Patch} {p q : Pose}
    (lo : l.Has a) (hi : r.Has b) (ha : A.Has P) (hb : B.Has Q)
    (h₁ : Among fp p) (h₂ : Among gp q)
    (u : fp.all (checkLeft l r A F G)) (v : gp.all (checkRight l r B F G)) :
    Faces a b P Q p q := by
  obtain ⟨f,hf,test⟩ := h₁.select u
  obtain ⟨g,hg,other⟩ := h₂.select v
  simp only [checkLeft,checkRight,Bool.and_eq_true] at test other
  obtain ⟨⟨⟨⟨pf,cone1⟩,fr⟩,arm1⟩,u⟩ := test
  obtain ⟨⟨⟨⟨pg,cone2⟩,ba⟩,arm2⟩,v⟩ := other
  obtain ⟨tf,X,hx,okx⟩ := Profile.sound hf pf
  obtain ⟨tg,Y,hy,oky⟩ := Profile.sound hg pg
  exact ⟨hf.axis.cone lo hi cone1,hg.axis.cone lo hi cone2,
    front_sound hf.axis (hf.center.minus ha) fr,front_sound hg.axis (hb.minus hg.center) ba,
    forward_sound hf.axis (oky.minus hf.center) (List.all_eq_true.mp u Y hy),
    forward_sound hg.axis (hg.center.minus okx) (List.all_eq_true.mp v X hx),
    tilt_sound tf hg.param (hg.axis.perp.scalar (hb.minus hg.center)) arm2,
    tilt_sound hf.param tg (hf.axis.perp.scalar (hf.center.minus ha)).neg arm1⟩

end ConjectureLab.Pack18.Guard
