module

public import ConjectureLab.Pack18.Fan
public import ConjectureLab.Pack18.Packed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous verification of strict halfplane inequalities

A batch is transposed: the fields contain the packed x coefficients,
y coefficients and right-hand sides. Each coordinate of a homogeneous
vertex multiplies a whole column. All lane bounds are proved below.
-/
@[expose] public section
namespace ConjectureLab.Pack18.Clip
open Packed

structure Batch where
  ones : Nat
  top : Nat
  a : Nat
  b : Nat
  k : Nat

def Batch.test (m : Batch) (p : Vertex) : Bool :=
  let hi := m.k*p.d + m.ones*(offset*(p.a+p.b))
  let lo := m.a*p.a + m.b*p.b + m.ones*(bias*p.d+1)
  ((m.top + hi - lo) &&& m.top) == m.top

structure Batch.Spec (m : Batch) (n : Nat) (f : Nat → Plane) : Prop where
  one : m.ones = Packed.ones n
  high : m.top = Packed.top n
  x : m.a = row n (fun i => (f i).a)
  y : m.b = row n (fun i => (f i).b)
  rhs : m.k = row n (fun i => (f i).k)
  range : ∀ i, i < n → (f i).valid

def Plane.Strict (l : Plane) (x y : ℝ) : Prop := l.x*x+l.y*y < l.c

variable {m : Batch} {n : Nat} {f : Nat → Plane} {p : Vertex}

private theorem hi_size {l : Plane} (ok : l.valid) (h : p.Bounds) :
    l.k*p.d + offset*(p.a+p.b) < flag := by
  simp only [Plane.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  apply lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul ok.2 h.den.le)
    (Nat.mul_le_mul_left offset (Nat.add_le_add h.u.le h.v.le)))
  decide

private theorem lo_size {l : Plane} (ok : l.valid) (h : p.Bounds) :
    l.a*p.a + l.b*p.b + (bias*p.d+1) < flag := by
  simp only [Plane.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  apply lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul ok.1.1 h.u.le)
    (Nat.mul_le_mul ok.1.2 h.v.le))
    (Nat.add_le_add_right (Nat.mul_le_mul_left bias h.den.le) 1))
  decide

theorem Batch.vertex (spec : m.Spec n f) (h : p.Bounds) (ok : m.test p)
    (i : Nat) (hi : i < n) : (f i).Strict p.x p.y := by
  simp only [test,spec.high,spec.one,spec.rhs,spec.x,spec.y,beq_iff_eq] at ok
  rw [row_mul,constant,row_add,row_mul,row_mul,row_add,constant,row_add] at ok
  have cert := test_sound (n:=n)
    (f:=fun j => (f j).k*p.d + offset*(p.a+p.b))
    (g:=fun j => (f j).a*p.a + (f j).b*p.b + (bias*p.d+1))
    (fun j hj => hi_size (spec.range j hj) h)
    (fun j hj => lo_size (spec.range j hj) h) ok i hi
  have exactBound : ((f i).a:ℝ)*p.a + ((f i).b:ℝ)*p.b + ((bias:ℝ)*p.d+1) ≤
      ((f i).k:ℝ)*p.d + (offset:ℝ)*(p.a+p.b:ℝ) := by exact_mod_cast cert
  have pos : 0 < (p.d:ℝ) := by exact_mod_cast h.pos
  unfold Plane.Strict Plane.x Plane.y Plane.c Vertex.x Vertex.y
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_lt_iff₀ pos]
  linarith only [exactBound]

theorem Batch.sound {x y : ℝ} (spec : m.Spec n f) (h : Enclosed m.test x y)
    (i : Nat) (hi : i < n) : (f i).Strict x y := by
  obtain ⟨v,hv,ok,up⟩ := h (f i).x (f i).y
  exact up.trans_lt (vertex spec hv ok i hi)

def Batch.make (n : Nat) (f : Nat → Plane) : Batch :=
  ⟨Packed.ones n,Packed.top n,row n (fun i => (f i).a),
    row n (fun i => (f i).b),row n (fun i => (f i).k)⟩

theorem Batch.spec_make (h : ∀ i, i < n → (f i).valid) : (Batch.make n f).Spec n f :=
  ⟨rfl,rfl,rfl,rfl,rfl,h⟩

end ConjectureLab.Pack18.Clip
