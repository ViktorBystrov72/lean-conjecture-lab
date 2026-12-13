module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Closed intervals with integer endpoints over a common denominator

The denominator need not be reduced. A membership proof supplies its
positivity. Every bound follows by ordinary ordered-field arithmetic.
-/
@[expose] public section
namespace ConjectureLab.Pack18.Guard

structure I where
  l : Int
  h : Int
  d : Int
  deriving Inhabited

namespace I

def Has (a : I) (x : ℝ) : Prop :=
  0 < (a.d:ℝ) ∧ (a.l:ℝ) ≤ a.d*x ∧ (a.d:ℝ)*x ≤ a.h

def fix (x d : Int) : I := ⟨x,x,d⟩
def zero := fix 0 1
def one := fix 1 1
def half := fix 1 2
def neg (a : I) : I := ⟨-a.h,-a.l,a.d⟩
def plus (a b : I) : I := ⟨a.l*b.d+b.l*a.d,a.h*b.d+b.h*a.d,a.d*b.d⟩
def minus (a b : I) := plus a b.neg
def times (a b : I) : I :=
  let p := a.l*b.l
  let q := a.l*b.h
  let r := a.h*b.l
  let s := a.h*b.h
  ⟨min (min p q) (min r s),max (max p q) (max r s),a.d*b.d⟩
def recip (a : I) : I := ⟨a.d*a.l,a.d*a.h,a.l*a.h⟩
def over (a b : I) := times a b.recip
def hull (a b : I) : I := ⟨min (a.l*b.d) (b.l*a.d),max (a.h*b.d) (b.h*a.d),a.d*b.d⟩
def left (a : I) := fix a.l a.d
def right (a : I) := fix a.h a.d
def absBound (a : I) := fix (max (-a.l) a.h) a.d
def lt (a b : I) := decide (a.h*b.d < b.l*a.d)
def le (a b : I) := decide (a.h*b.d ≤ b.l*a.d)
def pos (a : I) := decide (0 < a.l)
def nonneg (a : I) := decide (0 ≤ a.l)
def nonpos (a : I) := decide (a.h ≤ 0)

variable {a b : I} {x y z : ℝ}

theorem has_fix (k d : Int) (p : 0 < (d:ℝ)) : (fix k d).Has (k/(d:ℝ)) := by
  simp only [Has,fix,mul_div_cancel₀ _ p.ne',le_refl,and_self,p]

theorem has_zero : zero.Has 0 := by norm_num [zero,fix,Has]
theorem has_one : one.Has 1 := by norm_num [one,fix,Has]
theorem has_half : half.Has (1/2) := by norm_num [half,fix,Has]

theorem Has.neg (ha : a.Has x) : a.neg.Has (-x) := by
  simp only [Has,I.neg,Int.cast_neg,mul_neg,neg_le_neg_iff]
  exact ⟨ha.1,ha.2.2,ha.2.1⟩

theorem Has.plus (ha : a.Has x) (hb : b.Has y) : (a.plus b).Has (x+y) := by
  simp only [Has,I.plus,Int.cast_mul,Int.cast_add]
  refine ⟨mul_pos ha.1 hb.1,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right ha.2.1 hb.1.le,
      mul_le_mul_of_nonneg_right hb.2.1 ha.1.le]
  · linarith only [mul_le_mul_of_nonneg_right ha.2.2 hb.1.le,
      mul_le_mul_of_nonneg_right hb.2.2 ha.1.le]

theorem Has.minus (ha : a.Has x) (hb : b.Has y) : (a.minus b).Has (x-y) := by
  rw [sub_eq_add_neg]
  exact ha.plus hb.neg

theorem mul_between {l h x : ℝ} (lo : l ≤ x) (hi : x ≤ h) (y : ℝ) :
    min (l*y) (h*y) ≤ x*y ∧ x*y ≤ max (l*y) (h*y) := by
  rcases le_total 0 y with p|p
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right lo p),
      (mul_le_mul_of_nonneg_right hi p).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hi p),
      (mul_le_mul_of_nonpos_right lo p).trans (le_max_left _ _)⟩

theorem Has.times (ha : a.Has x) (hb : b.Has y) : (a.times b).Has (x*y) := by
  have l := mul_between hb.2.1 hb.2.2 (a.l:ℝ)
  have h := mul_between hb.2.1 hb.2.2 (a.h:ℝ)
  rw [mul_comm _ (a.l:ℝ),mul_comm _ (a.l:ℝ),mul_comm _ (a.l:ℝ)] at l
  rw [mul_comm _ (a.h:ℝ),mul_comm _ (a.h:ℝ),mul_comm _ (a.h:ℝ)] at h
  have m := mul_between ha.2.1 ha.2.2 ((b.d:ℝ)*y)
  simp only [Has,I.times,Int.cast_min,Int.cast_max,Int.cast_mul]
  rw [mul_mul_mul_comm (a.d:ℝ) (b.d:ℝ) x y]
  exact ⟨mul_pos ha.1 hb.1,(min_le_min l.1 h.1).trans m.1,m.2.trans (max_le_max l.2 h.2)⟩

theorem Has.pos (ha : a.Has x) (p : a.pos) : 0 < x := by
  have h : (0:ℝ) < a.l := by exact_mod_cast of_decide_eq_true p
  exact pos_of_mul_pos_right (h.trans_le ha.2.1) ha.1.le

theorem Has.nonneg (ha : a.Has x) (p : a.nonneg) : 0 ≤ x := by
  have h : (0:ℝ) ≤ a.l := by exact_mod_cast of_decide_eq_true p
  exact nonneg_of_mul_nonneg_right (h.trans ha.2.1) ha.1

theorem Has.nonpos (ha : a.Has x) (p : a.nonpos) : x ≤ 0 := by
  have h : (a.h:ℝ) ≤ 0 := by exact_mod_cast of_decide_eq_true p
  exact nonpos_of_mul_nonpos_right (ha.2.2.trans h) ha.1

theorem Has.recip (ha : a.Has x) (p : a.pos) : a.recip.Has (1/x) := by
  have hl : (0:ℝ) < a.l := by exact_mod_cast of_decide_eq_true p
  have hh := hl.trans_le (ha.2.1.trans ha.2.2)
  have hx := ha.pos p
  simp only [Has,I.recip,Int.cast_mul,← mul_div_assoc,mul_one]
  refine ⟨mul_pos hl hh,(le_div_iff₀ hx).mpr ?_,(div_le_iff₀ hx).mpr ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left ha.2.2 hl.le]
  · linarith only [mul_le_mul_of_nonneg_right ha.2.1 hh.le]

theorem Has.over (ha : a.Has x) (hb : b.Has y) (p : b.pos) : (a.over b).Has (x/y) := by
  rw [show x/y=x*(1/y) by ring]
  exact ha.times (hb.recip p)

theorem Has.lt (ha : a.Has x) (hb : b.Has y) (ok : a.lt b) : x < y :=
  (ha.minus hb).neg.pos (by
    simp only [I.lt,decide_eq_true_eq] at ok
    simp only [I.pos,I.minus,I.neg,I.plus,decide_eq_true_eq,neg_mul]
    omega) |> fun h => by linarith only [h]

theorem Has.le (ha : a.Has x) (hb : b.Has y) (ok : a.le b) : x ≤ y :=
  sub_nonpos.mp ((ha.minus hb).nonpos (by
    simp only [I.le,decide_eq_true_eq] at ok
    simp only [I.nonpos,I.minus,I.neg,I.plus,decide_eq_true_eq,neg_mul]
    omega))

theorem Has.hull (ha : a.Has x) (hb : b.Has y) (lo : x ≤ z) (hi : z ≤ y) :
    (a.hull b).Has z := by
  simp only [Has,I.hull,Int.cast_min,Int.cast_max,Int.cast_mul]
  refine ⟨mul_pos ha.1 hb.1,(min_le_left _ _).trans ?_,le_trans ?_ (le_max_right _ _)⟩
  · linarith only [mul_le_mul_of_nonneg_right (ha.2.1.trans
      (mul_le_mul_of_nonneg_left lo ha.1.le)) hb.1.le]
  · linarith only [mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hi hb.1.le).trans
      hb.2.2) ha.1.le]

end I
end ConjectureLab.Pack18.Guard
