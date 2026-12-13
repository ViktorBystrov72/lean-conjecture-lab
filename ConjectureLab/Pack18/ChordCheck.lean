module

public import ConjectureLab.Pack18.ConvexStrip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Checking chord strips at the corners of the terminal boxes -/
@[expose] public section
namespace ConjectureLab.Pack18.Guard
open Bridge ConjectureLab.PackingEndpoint

def V.rotate (a : V) : Nat → V
  | 0 => a
  | n+1 => (a.rotate n).perp

theorem V.Has.rotate {a : V} {u : Vec} (h : a.Has u) (n : Nat) :
    (a.rotate n).Has (Bridge.rotate u n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.perp

theorem Arc.rotate {a b : V} {u : Vec} (h : Arc a b u) (n : Nat) :
    Arc (a.rotate n) (b.rotate n) (Bridge.rotate u n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨v,w,l,r,hv,hw,hl,hr,ge,x,y⟩ := ih
    refine ⟨quarter v,quarter w,l,r,hv.perp,hw.perp,hl,hr,ge,?_,x⟩
    simp only [Bridge.rotate,quarter,y]
    ring

def clearTest (w z p q : V) :=
  let d := q.minus p
  let e := (d.cross (p.minus z)).absolute
  ((w.perp.scalar d).absolute.plus (e.plus e)).lt (w.scalar d)

def stripTest (w z p q : V) :=
  boxTest p fun x => boxTest q fun y => clearTest w z x y

def crossTest (P Q : V) (b : Patch) (n : Nat) :=
  let w := b.axis.rotate n
  (w.scalar (P.minus b.center)).lt I.half && I.half.neg.lt (w.scalar (Q.minus b.center)) &&
    stripTest (b.start.rotate n) b.center P Q && stripTest (b.stop.rotate n) b.center P Q

def chordTest (P Q : V) (b : Patch) := (List.range 4).any (crossTest P Q b)

variable {w z p q : V} {u Z P Q : Vec} {b : Patch} {f : Pose} {n : Nat}

theorem clear_sound (hw : w.Has u) (hz : z.Has Z) (hp : p.Has P) (hq : q.Has Q)
    (ok : clearTest w z p q) : Strip u Z P Q := by
  have d := hq.minus hp
  have h := (d.cross (hp.minus hz)).absolute
  have out := ((hw.perp.scalar d).absolute.plus (h.plus h)).lt (hw.scalar d) ok
  unfold Strip Clear
  rw [two_mul]
  exact out

theorem strip_sound (hw : w.Has u) (hz : z.Has Z) (hp : p.Has P) (hq : q.Has Q)
    (ok : stripTest w z p q) : Strip u Z P Q := by
  refine boxTest_sound (f:=fun t => Strip u Z t Q) (strip_first u Z Q) (g:=fun x => boxTest q (clearTest w z x)) ?_ hp ok
  intro x X hx test
  exact boxTest_sound (strip_final u Z X) (fun _ _ => clear_sound hw hz hx) hq test

theorem cross_sound (hp : p.Has P) (hq : q.Has Q) (hb : b.Has f) (ok : crossTest p q b n) :
    Crosses P Q f (Bridge.rotate (normal f) n) := by
  simp only [crossTest,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨first,last⟩,a⟩,e⟩ := ok
  have w := hb.axis.rotate n
  refine ⟨rotated _ _,?_,(w.scalar (hp.minus hb.center)).lt I.has_half first,
    I.has_half.neg.lt (w.scalar (hq.minus hb.center)) last⟩
  obtain ⟨v,y,l,r,hv,hy,hl,hr,ge,x,t⟩ := hb.arc.rotate n
  have h := Clear.mix_direction hl hr ge (strip_sound hv hb.center hp hq a)
    (strip_sound hy hb.center hp hq e)
  have eq : Bridge.rotate (normal f) n = mix l r v y := Prod.ext x t
  rw [eq]
  exact h

theorem chord_sound {bs : List Patch} (hp : p.Has P) (hq : q.Has Q)
    (hb : Among bs f) (test : bs.all (chordTest p q)) :
    ∃ u, Crosses P Q f u := by
  obtain ⟨b,h,ok⟩ := hb.select test
  obtain ⟨n,_,a⟩ := List.any_eq_true.mp ok
  exact ⟨_,cross_sound hp hq h a⟩

end ConjectureLab.Pack18.Guard
