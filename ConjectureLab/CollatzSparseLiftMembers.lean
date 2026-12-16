module

public import ConjectureLab.CollatzSparseLiftPrimary
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The deterministic mark rule for one group

The primary numerator fixes all possible first lengths, total
excesses and upper-half flags. Each admitted pair of indices
gives a unique start when there is room for the word.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts

open Frontier Finset

noncomputable section

variable {n m a b c x y z k h i j u v s t r d q w : ℕ}

variable {l L c₀ j₀ w₀ : ℕ}

def Admits (k L c₀ j₀ d t c j w h : ℕ) : Prop :=
  c₀ ∣ c ∧ c-j+h ≤ c₀-j₀+trailing t ∧ Within k L (2^(c₀-j₀)*t) d j w h

structure Member (n k L c₀ j₀ d t c j w h x v : ℕ) : Prop where
  level : h < L
  data : Cell n k (j+(L-h)) c j (L-h) w x v
  val : ExactThree (x+1) h
  cross : 2^(c₀-j₀)*t*w=2^h*(2^(c-j)*v)*d

theorem Cell.belongs (q : Cell n k a c j l w x v) (o : ExactThree (x+1) h) :
    ∃ c₀ j₀ w₀ d t, Primary n k (l+h) c₀ j₀ w₀ d t ∧
      Member n k (l+h) c₀ j₀ d t c j w h x v := by
  obtain ⟨c₀,j₀,w₀,d,t,p,_,eq⟩ := q.primary o
  refine ⟨c₀,j₀,w₀,d,t,p,?_,?_,o,eq⟩
  · have := q.pos; omega
  rwa [Nat.add_sub_cancel,← q.depth]

theorem mark_trailing (g : Gap c j w) (p : Primary n k L c₀ j₀ w₀ d t)
    (vp : 0 < v) (eq : 2^(c₀-j₀)*t*w=2^h*(2^(c-j)*v)*d) :
    c₀-j₀+trailing t=c-j+h+trailing v := by
  have tp : 0 < t := by have := p.unit; omega
  obtain ⟨ft,ot⟩ := split_spec tp
  obtain ⟨fv,ov⟩ := split_spec vp
  have od := (p.gap.den_unit p.den).2.1
  have lt : 2^(c₀-j₀)*t*w=2^(c₀-j₀+trailing t)*(oddPart t*w) := by
    rw [pow_add,mul_assoc (2^(c₀-j₀)) (2^trailing t),← mul_assoc (2^trailing t),← ft,mul_assoc]
  have rt : 2^h*(2^(c-j)*v)*d=2^(c-j+h+trailing v)*(oddPart v*d) := by
    rw [pow_add 2 (c-j+h),mul_assoc (2^(c-j+h)),← mul_assoc (2^trailing v),
      ← fv,pow_add 2 (c-j),mul_comm (2^(c-j)) (2^h)]
    ring
  have lo : oddPart t*w%2=1 := by rw [Nat.mul_mod,ot,g.odd]
  have ro : oddPart v*d%2=1 := by rw [Nat.mul_mod,ov,od]
  exact (split_eq lt lo).1.symm.trans (split_eq (eq.trans rt) ro).1

theorem Member.admits (m : Member n k L c₀ j₀ d t c j w h x v)
    (p : Primary n k L c₀ j₀ w₀ d t) : Admits k L c₀ j₀ d t c j w h := by
  have g := m.data.gap
  obtain ⟨unit,_,dp⟩ := p.gap.den_unit p.den
  have dv : d ∣ w := p.reduced.symm.dvd_of_dvd_mul_left (by rw [m.cross]; exact dvd_mul_left _ _)
  have vp : 0 < v := by have := m.data.unit; omega
  have e := mark_trailing g p vp m.cross
  refine ⟨(g.order_iff p.order unit).mp dv,by omega,?_⟩
  have z := (within_iff (l:=L-h) g dp m.cross k).mpr m.data.small
  rwa [Nat.sub_add_cancel m.level.le] at z

theorem Member.record (m : Member n k L c₀ j₀ d t c j w h x v)
    (p : Primary n k L c₀ j₀ w₀ d t) (room : j+(L-h)+c < n) :
    (jump x).ones=j+(L-h) ∧ (jump x).zeros=c ∧
      (jump x).ones+trailing ((jump x).next+1) =
        n+k+1+(trailing t+(c₀-j₀)-(c-j+h)) ∧
      (2^n < 2*(x+1) ↔ ¬Within (k+1) L (2^(c₀-j₀)*t) d j w h) := by
  have vp : 0 < v := by have := m.data.unit; omega
  have r := mark_trailing m.data.gap p vp m.cross
  obtain ⟨a,b,e⟩ := m.data.total
  refine ⟨a,b,by omega,?_⟩
  have z := within_iff (l:=L-h) m.data.gap (p.gap.den_unit p.den).2.2 m.cross (k+1)
  rw [Nat.sub_add_cancel m.level.le] at z
  rw [m.data.upper room,z,not_le,show k+1+c+1=k+c+2 by omega]

theorem Admits.numerator (f : Admits k L c₀ j₀ d t c j w h)
    (p : Primary n k L c₀ j₀ w₀ d t) (g : Gap c j w) :
    ∃ v, 0 < v ∧ 2^(c₀-j₀)*t*w=2^h*(2^(c-j)*v)*d ∧ 2^(k+c+1)*v*3^h ≤ 3^L := by
  have tp : 0 < t := by have := p.unit; omega
  obtain ⟨unit,_,dp⟩ := p.gap.den_unit p.den
  obtain ⟨q,eq⟩ := (g.order_iff p.order unit).mpr f.1
  have qp : 0 < q := by
    have u := g.wpos
    rw [eq] at u
    exact Nat.pos_of_mul_pos_left u
  have dv : 2^(c-j+h) ∣ 2^(c₀-j₀)*t := by
    apply (pow_dvd_pow 2 f.2.1).trans
    rw [pow_add]
    exact Nat.mul_dvd_mul_left _ ((trailing_ge tp).mp le_rfl)
  obtain ⟨r,rh⟩ := dv
  have rp : 0 < r := by
    have u : 0 < 2^(c₀-j₀)*t := by positivity
    rw [rh] at u
    exact Nat.pos_of_mul_pos_left u
  have e : 2^(c₀-j₀)*t*w = 2^h*(2^(c-j)*(r*q))*d := by rw [eq,rh,pow_add]; ring
  refine ⟨r*q,Nat.mul_pos rp qp,e,?_⟩
  have z := f.2.2
  unfold Within at z
  have id : 2^(k+c+1)=2^(k+1)*2^j*2^(c-j) := by
    rw [mul_assoc,← pow_add,Nat.add_sub_of_le g.jlt.le,← pow_add,
      show k+1+c=k+c+1 by omega]
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos dp (Nat.two_pow_pos h))
  rw [id,← mul_assoc (3^L)]
  apply le_trans _ z
  apply le_of_eq
  calc
    _ = 2^(k+1)*2^j*(2^h*(2^(c-j)*(r*q))*d)*3^h := by ring
    _ = _ := by rw [← e]; ring

theorem Admits.exists_member (f : Admits k L c₀ j₀ d t c j w h)
    (p : Primary n k L c₀ j₀ w₀ d t) (g : Gap c j w) (room : j+(L-h)+c ≤ n) :
    ∃ x v, Member n k L c₀ j₀ d t c j w h x v := by
  obtain ⟨v,vp,e,q⟩ := f.numerator p g
  have hi : 3^h < 3^L := by
    have big : 1 < 2^(k+c+1)*v := (Nat.one_lt_pow (Nat.succ_ne_zero _) (by decide)).trans_le
      (Nat.le_mul_of_pos_right _ vp)
    exact (lt_mul_of_one_lt_left (by positivity) big).trans_le q
  have le := (Nat.pow_lt_pow_iff_right (by decide : 1<3)).mp hi
  have small : 2^(k+c+1)*v ≤ 3^(L-h) := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (3:ℕ)^h)
    rwa [← pow_add,Nat.sub_add_cancel le.le]
  have r : RootPhase n k (L-h+h) (2^(c₀-j₀)*t) d := by
    rw [Nat.sub_add_cancel le.le]
    exact p.phase
  obtain ⟨x,z,o⟩ := recover g rfl (by omega) room vp small r e
  exact ⟨x,v,le,z,o,e⟩

theorem admitted_iff (p : Primary n k L c₀ j₀ w₀ d t) (g : Gap c j w)
    (room : j+(L-h)+c ≤ n) :
    Admits k L c₀ j₀ d t c j w h ↔
      ∃ x v, Member n k L c₀ j₀ d t c j w h x v :=
  ⟨fun f => f.exists_member p g room,fun ⟨_,_,m⟩ => m.admits p⟩

theorem Member.unique (m : Member n k L c₀ j₀ d t c j w h x v)
    (q : Member n k L c₀ j₀ d t c j w h y u) :
    x=y ∧ v=u := m.data.unique q.data

theorem Primary.own (p : Primary n k L c₀ j₀ w₀ d t) :
    Admits k L c₀ j₀ d t c₀ j₀ w₀ 0 :=
  ⟨dvd_refl _,by omega,p.limit⟩

theorem Member.maximal (m : Member n k L c₀ j₀ d t c j w h x v)
    (p : Primary n k L c₀ j₀ w₀ d t) :
    trailing v ≤ trailing t ∧
      (trailing v=trailing t → h=0 ∧ (c₀=c ∨ c₀=1 ∧ c=2)) := by
  have e := mark_trailing m.data.gap p (by have := m.data.unit; omega) m.cross
  have le := (p.gap.mono m.data.gap (m.admits p).1).1
  exact ⟨by omega,fun eq => ⟨by omega,p.gap.tie m.data.gap (m.admits p).1 (by omega)⟩⟩

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts
