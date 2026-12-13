module

public import ConjectureLab.Pack18.Survey
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Interval witnesses for wall support at a terminal corner -/
@[expose] public section
namespace ConjectureLab.Pack18.Guard
open Bridge Wall Wall.Stone ConjectureLab.PackingEndpoint

def tick (z : Int) : I := I.fix z 1000000000000
noncomputable def val (z : Int) : ℝ := z / 1000000000000

theorem tick_has (z : Int) : (tick z).Has (val z) := by
  simpa only [tick,val,Int.cast_ofNat] using I.has_fix z 1000000000000 (by norm_num)

def slopes (l u probe : I) (b : Foot) :=
  let d := I.one.plus b.axis.x
  let a := b.tip.x.minus probe
  (b.axis.y.nonpos || ((d.times l).pos && (b.axis.y.over (d.times l)).le a)) &&
    (b.axis.y.nonneg || (d.pos && u.pos &&
      a.le ((b.axis.x.times (I.one.plus (b.axis.y.over d))).over u)))

variable {l u probe : I} {r R L ξ : ℝ} {b : Foot} {p : Stone}

theorem slopes_ok (lo : l.Has r) (hi : u.Has R) (w : probe.Has ξ) (hp : b.Has p)
    (ok : slopes l u probe b) :
    (0 < p.s → p.s / ((1+p.c)*r) ≤ p.tip.1-ξ) ∧
    (p.s < 0 → p.tip.1-ξ ≤ p.c*(1+p.s/(1+p.c))/R) := by
  simp only [slopes,Bool.and_eq_true,Bool.or_eq_true] at ok
  have c : b.axis.x.Has p.c := hp.2.1
  have s : b.axis.y.Has p.s := hp.2.2
  have d := I.has_one.plus c
  have a := hp.tip.1.minus w
  constructor
  · intro pos
    rcases ok.1 with h|⟨t,z⟩
    · exact (pos.not_ge (s.nonpos h)).elim
    · exact (s.over (d.times lo) t).le a z
  · intro neg
    rcases ok.2 with h|⟨⟨v,t⟩,z⟩
    · exact (neg.not_ge (s.nonneg h)).elim
    · exact a.le ((c.times (I.has_one.plus (s.over d v))).over hi t) z

structure Station where
  last : Cloud
  vertical : List Cloud
  horizontal : List Cloud
  box : V
  levelX : Int
  levelY : Int
  probe : Int
  coupled : Bool

namespace Station

def SeenAt (s : Station) (t : Survey L) :=
  Seen t s.last ∧ Observed t s.vertical ∧ Observed t s.horizontal

def mx (s : Station) := if s.coupled then s.box.x.minus (tick s.probe) else tick s.probe
def my (s : Station) (l u : I) := s.box.y.minus ((l.hull u).times (tick s.probe))

def ready (s : Station) (l u : I) (b : Foot) :=
  b.tip.subset s.box && upper s.mx (tick s.levelY) b &&
    (if s.coupled then upper (s.my l u) (tick s.levelX) b.turn else
      slopes l u (tick s.probe) b)

def check (s : Station) (l u : I) :=
  s.last.data.all (fun z => (Foot.ofPatch z).axis.x.pos && s.ready l u (Foot.ofPatch z)) &&
    checkLine false s.mx (tick s.levelY) s.last.key s.vertical &&
    (if s.coupled then checkLine true (s.my l u) (tick s.levelX) s.last.key s.horizontal
      else s.horizontal.isEmpty)

variable {s : Station} {t : Survey L}

theorem checked (seen : s.SeenAt t) (lo : l.Has r) (hi : u.Has R) (pos : 0 < r)
    (ok : s.check l u) :
    ∃ P, s.box.Has P ∧ (t.pose s.last.key).dist P ≤ 1/2 ∧
      Corner L (s.horizontal.length+1) (s.vertical.length+1) r R P := by
  obtain ⟨hx,hv,hh⟩ := seen
  unfold check at ok
  obtain ⟨z,hcheck⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨choose,vcheck⟩ := Bool.and_eq_true_iff.mp z
  obtain ⟨a,b,ha,hb,good⟩ := hx.choose (f:=s.ready l u) choose
  unfold ready at good
  obtain ⟨both,side⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨box,up⟩ := Bool.and_eq_true_iff.mp both
  have tip := hb.tip.subset box
  refine ⟨a.tip,tip,ha.tip,?_⟩
  intro w cone
  obtain ⟨x,y,d,e⟩ := cone
  have vline {ξ : ℝ} (h : s.mx.Has ξ) :=
    line_paid (h:=false) hx ha hb h (tick_has _) up hv vcheck
  cases hc : s.coupled with
  | false =>
    simp only [hc,Bool.false_eq_true,↓reduceIte,List.isEmpty_iff] at side hcheck
    rw [hcheck]
    have cross : s.mx.Has (val s.probe) := by
      simpa only [mx,hc,Bool.false_eq_true,↓reduceIte] using tick_has s.probe
    obtain ⟨a₁,a₂⟩ := slopes_ok lo hi (tick_has _) hb side
    simpa only [List.length_nil,Nat.cast_zero,zero_add] using
      pays_single ha.good (vline cross) x pos d e a₁ a₂
  | true =>
    simp only [hc,↓reduceIte] at side hcheck
    have dx : s.mx.Has (a.tip.1 - val s.probe) := by
      simpa only [mx,hc,↓reduceIte] using tip.1.minus (tick_has s.probe)
    have dy : (s.my l u).Has (a.tip.2 - w.2/w.1 * val s.probe) :=
      tip.2.minus ((lo.hull hi d e).times (tick_has _))
    have paid := line_paid (h:=true) hx ha hb dy (tick_has _) side hh hcheck
    apply pays_double (p:=a) x.le y.le (vline dx) paid
    field_simp
    ring

end Station
end ConjectureLab.Pack18.Guard
