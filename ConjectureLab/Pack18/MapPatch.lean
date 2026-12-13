module

public import ConjectureLab.Pack18.Patch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Changing the coordinate system of an enclosure -/
@[expose] public section
namespace ConjectureLab.Pack18.Guard
open Angle Bridge ConjectureLab.PackingEndpoint

def I.clamp (u : I) : I := ⟨max 0 u.l,min u.d u.h,u.d⟩

def I.reflChart (u : I) := (I.one.minus u.clamp).over (I.one.plus u.clamp)

theorem I.Has.reflChart {a : I} {x : ℝ} (h : a.Has x) (ok : x ∈ Set.Icc (0:ℝ) 1) :
    a.reflChart.Has ((1-x)/(1+x)) := by
  have hc : a.clamp.Has x := by
    simp only [I.Has,I.clamp,Int.cast_max,Int.cast_min,Int.cast_zero]
    exact ⟨h.1,max_le (mul_nonneg h.1.le ok.1) h.2.1,
      le_min (mul_le_of_le_one_right h.1.le ok.2) h.2.2⟩
  apply (I.has_one.minus hc).over (I.has_one.plus hc)
  have pos : 0 < a.d := by exact_mod_cast h.1
  simp only [I.pos,I.plus,I.one,I.fix,I.clamp,decide_eq_true_eq,one_mul,mul_one]
  omega

def V.move (s : Mirror) (v : V) : V :=
  match s with
  | .swap => v.swap
  | .flipX => ⟨v.invert.x,v.y⟩
  | .flipY => ⟨v.x,v.invert.y⟩

def Patch.move (s : Mirror) (b : Patch) : Patch :=
  ⟨b.center.move s,b.axis.swap,b.param.reflChart,b.start.swap,b.stop.swap⟩

def projectBox (g : List Mirror) (b : Patch) := g.foldl (fun v s => v.move s) b
noncomputable def projectPose (g : List Mirror) (p : Pose) := g.foldl (fun q s => s.move q) p
noncomputable def projectPoint (g : List Mirror) (x : Point) := g.foldl (fun y s => s.pointMap y) x

variable {b : Patch} {p q : Pose} {L : ℝ}

theorem Patch.Has.move (h : b.Has p) (s : Mirror) (fit : Fits L p) :
    (b.move s).Has (s.move p) := by
  obtain ⟨_,c,d⟩ := reflection fit.chart
  have eq : normal (s.move p) = swap (normal p) := by
    simp only [normal,Mirror.move,swap,c,d]
  constructor
  · cases s
    · exact h.center.swap
    · exact ⟨h.center.invert.1,h.center.2⟩
    · exact ⟨h.center.1,h.center.invert.2⟩
  · rw [eq]
    exact h.axis.swap
  · exact h.param.reflChart fit.chart
  · rw [eq]
    obtain ⟨u,v,l,r,a,z,hl,hr,ge,x,y⟩ := h.arc
    exact ⟨swap u,swap v,l,r,a.swap,z.swap,hl,hr,ge,y,x⟩

theorem projected (g : List Mirror) (fit : Fits L p) : Fits L (projectPose g p) := by
  induction g generalizing p with
  | nil => exact fit
  | cons s g ih => exact ih (s.fits fit)

theorem project_ok (g : List Mirror) (fit : Fits L p) (h : b.Has p) :
    (projectBox g b).Has (projectPose g p) := by
  induction g generalizing p b with
  | nil => exact h
  | cons s g ih => exact ih (s.fits fit) (h.move s fit)

theorem project_apart (g : List Mirror) (fp : Fits L p) (fq : Fits L q)
    (dis : Disjoint p.openSquare q.openSquare) :
    Disjoint (projectPose g p).openSquare (projectPose g q).openSquare := by
  induction g generalizing p q with
  | nil => exact dis
  | cons s g ih => exact ih (s.fits fp) (s.fits fq) (s.move_disjoint fp.chart fq.chart dis)

theorem project_dist (g : List Mirror) (fit : Fits L p) (x : Point) :
    (projectPose g p).dist (projectPoint g x) = p.dist x := by
  induction g generalizing p x with
  | nil => rfl
  | cons s g ih => exact (ih (s.fits fit) (s.pointMap x)).trans (s.dist p fit.chart x)

end ConjectureLab.Pack18.Guard
