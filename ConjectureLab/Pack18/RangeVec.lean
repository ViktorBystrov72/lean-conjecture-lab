module

public import ConjectureLab.Pack18.Range
public import ConjectureLab.Pack18.Chord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bounds for planar coordinates and directions -/
@[expose] public section
namespace ConjectureLab.Pack18.Guard
open ConjectureLab.PackingEndpoint

namespace I

def absolute (a : I) : I := ⟨0,max (-a.l) a.h,a.d⟩
def subset (a b : I) : Bool :=
  0 < b.d && b.l*a.d ≤ a.l*b.d && a.h*b.d ≤ b.h*a.d

variable {a b : I} {x y : ℝ}

theorem Has.absolute (ha : a.Has x) : a.absolute.Has |x| := by
  simp only [I.absolute,Has,Int.cast_zero,Int.cast_max,Int.cast_neg]
  refine ⟨ha.1,mul_nonneg ha.1.le (abs_nonneg _),?_⟩
  rw [← abs_of_pos ha.1,← abs_mul]
  exact abs_le.mpr ⟨by linarith only [ha.2.1,le_max_left (-(a.l:ℝ)) a.h],
    ha.2.2.trans (le_max_right _ _)⟩

theorem Has.subset (ha : a.Has x) (test : a.subset b) : b.Has x := by
  simp only [I.subset,Bool.and_eq_true,decide_eq_true_eq] at test
  have pos : (0:ℝ) < b.d := by exact_mod_cast test.1.1
  have lo : (b.l:ℝ)*a.d ≤ a.l*b.d := by exact_mod_cast test.1.2
  have hi : (a.h:ℝ)*b.d ≤ b.h*a.d := by exact_mod_cast test.2
  refine ⟨pos,le_of_mul_le_mul_right ?_ ha.1,le_of_mul_le_mul_right ?_ ha.1⟩
  · linarith only [lo,mul_le_mul_of_nonneg_right ha.2.1 pos.le]
  · linarith only [hi,mul_le_mul_of_nonneg_right ha.2.2 pos.le]

theorem Has.segment (ha : a.Has x) (hb : a.Has y) (u : ℝ) (lo : x ≤ u) (hi : u ≤ y) :
    a.Has u := ⟨ha.1,ha.2.1.trans (mul_le_mul_of_nonneg_left lo ha.1.le),
      (mul_le_mul_of_nonneg_left hi ha.1.le).trans hb.2.2⟩

theorem Has.ends (ha : a.Has x) :
    ∃ l h, a.left.Has l ∧ a.right.Has h ∧ l ≤ x ∧ x ≤ h :=
  ⟨_,_,has_fix _ _ ha.1,has_fix _ _ ha.1,(div_le_iff₀ ha.1).mpr
    (by rw [mul_comm]; exact ha.2.1),(le_div_iff₀ ha.1).mpr
    (by rw [mul_comm]; exact ha.2.2)⟩

theorem has_U : (fix 4822876 1000000).Has U := by norm_num [fix,Has,U]

end I

structure V where
  x : I
  y : I
  deriving Inhabited

namespace V

def Has (a : V) (p : Vec) := a.x.Has p.1 ∧ a.y.Has p.2
def plus (a b : V) : V := ⟨a.x.plus b.x,a.y.plus b.y⟩
def minus (a b : V) : V := ⟨a.x.minus b.x,a.y.minus b.y⟩
def perp (a : V) : V := ⟨a.y.neg,a.x⟩
def scalar (a b : V) := (a.x.times b.x).plus (a.y.times b.y)
def cross (a b : V) := (a.x.times b.y).minus (a.y.times b.x)
def invert (a : V) : V :=
  ⟨(I.fix 4822876 1000000).minus a.x,(I.fix 4822876 1000000).minus a.y⟩
def swap (a : V) : V := ⟨a.y,a.x⟩
def subset (a b : V) := a.x.subset b.x && a.y.subset b.y
def cone (a : V) (r R : I) := a.x.pos && a.y.pos && (r.times a.x).le a.y && a.y.le (R.times a.x)

variable {a b : V} {p q : Vec}

theorem Has.plus (ha : a.Has p) (hb : b.Has q) : (a.plus b).Has (p+q) :=
  ⟨ha.1.plus hb.1,ha.2.plus hb.2⟩
theorem Has.minus (ha : a.Has p) (hb : b.Has q) : (a.minus b).Has (p-q) :=
  ⟨ha.1.minus hb.1,ha.2.minus hb.2⟩
theorem Has.perp (ha : a.Has p) : a.perp.Has (quarter p) := ⟨ha.2.neg,ha.1⟩
theorem Has.scalar (ha : a.Has p) (hb : b.Has q) : (a.scalar b).Has (dot p q) :=
  (ha.1.times hb.1).plus (ha.2.times hb.2)
theorem Has.cross (ha : a.Has p) (hb : b.Has q) : (a.cross b).Has (Bridge.det p q) :=
  (ha.1.times hb.2).minus (ha.2.times hb.1)
theorem Has.swap (ha : a.Has p) : a.swap.Has (Bridge.swap p) := ⟨ha.2,ha.1⟩
theorem Has.invert (ha : a.Has p) : a.invert.Has (Bridge.invert p) :=
  ⟨I.has_U.minus ha.1,I.has_U.minus ha.2⟩
theorem Has.subset (ha : a.Has p) (ok : a.subset b) : b.Has p := by
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨ha.1.subset x,ha.2.subset y⟩

theorem Has.cone {r R : ℝ} {l h : I} (ha : a.Has p) (hl : l.Has r) (hh : h.Has R)
    (test : a.cone l h) : Bridge.InCone r R p := by
  simp only [V.cone,Bool.and_eq_true] at test
  obtain ⟨⟨⟨u,v⟩,lo⟩,hi⟩ := test
  have pos := ha.1.pos u
  exact ⟨pos,ha.2.pos v,(le_div_iff₀ pos).mpr ((hl.times ha.1).le ha.2 lo),
    (div_le_iff₀ pos).mpr (ha.2.le (hh.times ha.1) hi)⟩

end V
end ConjectureLab.Pack18.Guard
