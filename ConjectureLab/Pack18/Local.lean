module

public import ConjectureLab.Pack18.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Local constraints from ownership and the other occupied marks

A comparison with a competitor is performed at both angular endpoints.
An occupied mark of a different tile cannot be in the open square.
-/
@[expose] public section
namespace ConjectureLab.Pack18.Clip
open Angle

structure Raw where
  a : Int
  b : Int
  k : Int

def Raw.valid (f : Raw) : Bool :=
  -(offset:Int) ≤ f.a && f.a ≤ offset && -(offset:Int) ≤ f.b && f.b ≤ offset &&
  -(bias:Int) ≤ f.k && f.k ≤ bias

def Raw.line (f : Raw) : Plane := ⟨shift f.a,shift f.b,((bias:Int)+f.k).toNat⟩
noncomputable def Raw.eval (f : Raw) (x y : ℝ) := (f.a:ℝ)*x + (f.b:ℝ)*y - f.k
def Raw.sub (f g : Raw) : Raw := ⟨f.a-g.a,f.b-g.b,f.k-g.k⟩
def Raw.raise (f : Raw) (d : Nat) : Raw := ⟨f.a,f.b,f.k+d⟩

theorem Raw.components {f : Raw} (ok : f.valid) :
    f.line.valid ∧ f.line.x = (f.a:ℝ) ∧ f.line.y = (f.b:ℝ) ∧ f.line.c = (f.k:ℝ) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,g⟩ := ok
  refine ⟨?_,unshift ⟨a,b⟩,unshift ⟨c,d⟩,?_⟩
  · rw [Plane.valid,Bool.and_eq_true,Bool.and_eq_true]
    refine ⟨⟨decide_eq_true (shift_le ⟨a,b⟩),decide_eq_true (shift_le ⟨c,d⟩)⟩,
      decide_eq_true ?_⟩
    simp only [line]
    omega
  · have h : (((bias:Int)+f.k).toNat:Int) - (bias:Int) = f.k := by omega
    unfold Plane.c line
    exact_mod_cast h

theorem Raw.sound {f : Raw} {x y : ℝ} (ok : f.valid) (h : f.eval x y ≤ 0) :
    f.line.Holds x y := by
  obtain ⟨_,a,b,c⟩ := components ok
  rw [Plane.Holds,a,b,c]
  exact sub_nonpos.mp h

theorem Raw.strict {f : Raw} {x y : ℝ} (ok : f.valid) (h : f.line.Strict x y) :
    f.eval x y < 0 := by
  obtain ⟨_,a,b,c⟩ := components ok
  rw [Plane.Strict,a,b,c] at h
  exact sub_neg.mpr h

def Raw.batch (f : Nat → Raw) := Batch.make 8 (fun l => (f l).line)
def Raw.allValid (f : Nat → Raw) := (List.range 8).all fun l => (f l).valid

theorem Raw.eval_batch {f : Nat → Raw} {x y : ℝ} (ok : allValid f)
    (h : Enclosed (batch f).test x y) (l : Nat) (hl : l < 8) :
    (f l).eval x y < 0 := by
  have all (i : Nat) (hi : i < 8) : (f i).valid := List.all_eq_true.mp ok _ (List.mem_range.mpr hi)
  have spec := Batch.spec_make (f:=fun i=>(f i).line) (n:=8)
    (fun i hi => (Raw.components (all i hi)).1)
  exact Raw.strict (all l hl) (Batch.sound spec h l hl)

def atMark (K e z : Nat) (m : Mark) : Raw :=
  let a := nx K e z
  let b := ny K e z
  ⟨a,b,a*Rack.mx m+b*Rack.my m⟩

noncomputable def dx (p : Pose) (m : Mark) := p.x-(mark m).1
noncomputable def dy (p : Pose) (m : Mark) := p.y-(mark m).2

theorem reverse_dist (p : Pose) (m : Mark) : Angle.norm p.t (dx p m) (dy p m) = p.dist (mark m) := by
  rw [← norm_neg]
  simp only [dx,dy,neg_sub,Pose.dist,Angle.norm]

variable {K i e : Nat} {L : ℝ} {p q : Pose} {m j : Mark}

theorem mark_eval (hk : 0 < K) (he : e ≤ K) (z : Nat) (m : Mark) (p : Pose) :
    (atMark K e z m).eval (X p) (Y p) =
    (Q K e:ℝ)*D*signed z (t K e) (dx p m) (dy p m) := by
  have s := project hk he z (dx p m) (dy p m)
  rw [mul_right_comm,mul_comm _ (D:ℝ),← s]
  simp only [Raw.eval,atMark,Int.cast_add,Int.cast_mul,Int.cast_natCast,
    X,Y,dx,dy,mark,show Rack.D = D from rfl]
  have pos := Dpos
  field_simp
  ring

def near (K i : Nat) (m j : Mark) (z l : Nat) : Raw :=
  let e := i + l/4
  (atMark K e (l%4) j).sub (atMark K e z m)

def other (K i : Nat) (j : Mark) (l : Nat) : Raw :=
  let e := i + l/4
  (atMark K e (l%4) j).raise (inner K e)

theorem near_impossible (hi : InBand K i p.t) (h : Owns L p m) {z : Nat}
    (ok : Raw.allValid (near K i m j z))
    (enc : Enclosed (Raw.batch (near K i m j z)).test (X p) (Y p)) : False := by
  have bound (e : Nat) (a : e=i ∨ e=i+1) :
      Angle.norm (t K e) (dx p j) (dy p j) < signed z (t K e) (dx p m) (dy p m) := by
    obtain ⟨d,hd,r⟩ := norm_signed (t K e) (dx p j) (dy p j)
    let l := 4*(e-i)+d
    have h1 : i+l/4=e := by unfold l; omega
    have h2 : l%4=d := by unfold l; omega
    have u := Raw.eval_batch ok enc l (by unfold l; omega)
    simp only [near,h1,h2] at u
    have comp : (atMark K e d j).eval (X p) (Y p) < (atMark K e z m).eval (X p) (Y p) := by
      simp only [Raw.eval,Raw.sub,Int.cast_sub] at u ⊢
      linarith only [u]
    have hk := Nat.zero_lt_of_lt hi.1
    have he : e ≤ K := by have := hi.1; omega
    rw [mark_eval hk he,mark_eval hk he] at comp
    rw [r]
    exact lt_of_mul_lt_mul_left comp (mul_pos (qpos hk e) Dpos).le
  have close : Angle.norm p.t (dx p m) (dy p m) ≤ Angle.norm p.t (dx p j) (dy p j) := by
    rw [reverse_dist,reverse_dist]
    exact h.nearest j
  rcases nearest_endpoint hi.band close z with lo|up
  · exact (bound _ (.inl rfl)).not_ge lo
  · exact (bound _ (.inr rfl)).not_ge up

theorem other_impossible (hi : InBand K i p.t) (h : Owns L q j)
    (dis : Disjoint p.openSquare q.openSquare)
    (ok : Raw.allValid (other K i j))
    (enc : Enclosed (Raw.batch (other K i j)).test (X p) (Y p)) : False := by
  have bound (e : Nat) (a : e=i ∨ e=i+1) :
      Angle.norm (t K e) (dx p j) (dy p j) < (1/2)*discountK K := by
    obtain ⟨z,hz,r⟩ := norm_signed (t K e) (dx p j) (dy p j)
    let l := 4*(e-i)+z
    have h1 : i+l/4=e := by unfold l; omega
    have h2 : l%4=z := by unfold l; omega
    have u := Raw.eval_batch ok enc l (by unfold l; omega)
    simp only [other,h1,h2] at u
    have comp : (atMark K e z j).eval (X p) (Y p) < inner K e := by
      simp only [Raw.eval,Raw.raise,Int.cast_add,Int.cast_natCast] at u ⊢
      linarith only [u]
    have hk := Nat.zero_lt_of_lt hi.1
    have he : e ≤ K := by have := hi.1; omega
    rw [mark_eval hk he] at comp
    rw [r]
    apply lt_of_mul_lt_mul_left _ (mul_pos (qpos hk e) Dpos).le
    linarith only [comp,inner_le hk e]
  have apart : 1/2 ≤ Angle.norm p.t (dx p j) (dy p j) := by
    rw [reverse_dist]
    exact le_of_not_gt fun inside => Set.disjoint_left.mp dis inside h.open_mark
  have endpoints := norm_endpoint hi.band (by norm_num) apart
  rw [disc_eq] at endpoints
  rcases endpoints with a|b
  · exact (bound _ (.inl rfl)).not_ge a
  · exact (bound _ (.inr rfl)).not_ge b

end ConjectureLab.Pack18.Clip
