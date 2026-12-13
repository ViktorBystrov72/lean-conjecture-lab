module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact rational intersections of grid halfplanes

Coordinates in this module are in billionths. Normals and constants are
stored with offsets, so that the hot path uses only natural numbers.
-/
@[expose] public section
namespace ConjectureLab.Pack18.Clip

def offset : Nat := 2^27
def bias : Nat := 2^60

structure Plane where
  a : Nat
  b : Nat
  k : Nat
  deriving DecidableEq

noncomputable def Plane.x (l : Plane) : ℝ := (l.a : ℝ) - offset
noncomputable def Plane.y (l : Plane) : ℝ := (l.b : ℝ) - offset
noncomputable def Plane.c (l : Plane) : ℝ := (l.k : ℝ) - bias
def Plane.Holds (l : Plane) (x y : ℝ) := l.x*x + l.y*y ≤ l.c
def Plane.valid (l : Plane) : Bool := l.a ≤ 2*offset && l.b ≤ 2*offset && l.k ≤ 2*bias
def Plane.flip (l : Plane) : Plane := ⟨2*offset-l.a,2*offset-l.b,2*bias-l.k⟩
noncomputable def Plane.det (l r : Plane) := l.x*r.y-r.x*l.y

theorem Plane.reverse {l : Plane} {x y : ℝ} (ok : l.valid) (h : ¬l.Holds x y) :
    l.flip.Holds x y := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  simp only [Holds,Plane.x,Plane.y,Plane.c,flip,Nat.cast_sub ok.1.1,
    Nat.cast_sub ok.1.2,Nat.cast_sub ok.2,Nat.cast_mul,Nat.cast_ofNat] at h ⊢
  push Not at h
  linarith only [h]

structure Vertex where
  a : Nat
  b : Nat
  d : Nat

noncomputable def Vertex.x (p : Vertex) : ℝ := p.a/(p.d:ℝ)
noncomputable def Vertex.y (p : Vertex) : ℝ := p.b/(p.d:ℝ)
def Vertex.small (p : Vertex) : Bool :=
  0 < p.d && p.d < 2^56 && p.a < 2^90 && p.b < 2^90

structure Vertex.Bounds (p : Vertex) : Prop where
  pos : 0 < p.d
  den : p.d < 2^56
  u : p.a < 2^90
  v : p.b < 2^90

theorem Vertex.bounds {p : Vertex} (h : p.small) : p.Bounds := by
  simp only [small,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

def part (s t a b c d : Nat) := a*d + s*b + t*c

theorem part_diff {s t a b c d : Nat} (h : part s t c d a b ≤ part s t a b c d) :
    ((part s t a b c d - part s t c d a b : Nat) : ℝ) =
    ((a:ℝ)-s)*(d-t)-((c:ℝ)-s)*(b-t) := by
  rw [Nat.cast_sub h]
  unfold part
  push_cast
  ring

def crossing (l r : Plane) (f : Vertex → Bool) : Bool :=
  let d := part offset offset l.a l.b r.a r.b
  let d' := part offset offset r.a r.b l.a l.b
  let a := part bias offset l.k l.b r.k r.b
  let a' := part bias offset r.k r.b l.k l.b
  let b := part offset bias l.a l.k r.a r.k
  let b' := part offset bias r.a r.k l.a l.k
  let v := Vertex.mk (a-a') (b-b') (d-d')
  a' ≤ a && b' ≤ b && v.small && f v

structure Meets (l r : Plane) (p : Vertex) : Prop where
  positive : 0 < l.det r
  left : l.x*p.x + l.y*p.y = l.c
  right : r.x*p.x + r.y*p.y = r.c

theorem crossing_sound {l r : Plane} {f : Vertex → Bool} (ok : crossing l r f) :
    ∃ p, p.Bounds ∧ Meets l r p ∧ f p := by
  simp only [crossing,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hx,hy⟩,small⟩,check⟩ := ok
  let p := Vertex.mk
    (part bias offset l.k l.b r.k r.b - part bias offset r.k r.b l.k l.b)
    (part offset bias l.a l.k r.a r.k - part offset bias r.a r.k l.a l.k)
    (part offset offset l.a l.b r.a r.b - part offset offset r.a r.b l.a l.b)
  have size : p.Bounds := Vertex.bounds small
  have pos : 0 < (p.d:ℝ) := by exact_mod_cast size.pos
  have hn : part offset offset r.a r.b l.a l.b ≤ part offset offset l.a l.b r.a r.b :=
    (Nat.sub_pos_iff_lt.mp size.pos).le
  have hd : (p.d:ℝ) = l.det r := part_diff hn
  have ha : (p.a:ℝ) = l.c*r.y-r.c*l.y := part_diff hx
  have hb : (p.b:ℝ) = l.x*r.c-r.x*l.c := part_diff hy
  refine ⟨p,size,⟨hd ▸ pos,?_,?_⟩,check⟩
  · rw [Vertex.x,Vertex.y,← mul_div_assoc,← mul_div_assoc,← add_div,
      div_eq_iff pos.ne',hd,ha,hb,Plane.det]
    ring
  · rw [Vertex.x,Vertex.y,← mul_div_assoc,← mul_div_assoc,← add_div,
      div_eq_iff pos.ne',hd,ha,hb,Plane.det]
    ring

end ConjectureLab.Pack18.Clip
