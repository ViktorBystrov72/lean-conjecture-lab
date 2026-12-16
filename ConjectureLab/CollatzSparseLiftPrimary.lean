module

public import ConjectureLab.CollatzSparseLiftOrders
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canonical representatives of groups

Reduce the denominator, take the order of two and then return to
the least zero length. A group has exactly one such representative.
All comparisons with the normalized position use cross products.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts

open Frontier Finset

noncomputable section

variable {n m a b c x y z k h i j u v s t r d q w : ℕ}

variable {l U W c' j' w' d' t' : ℕ}

theorem Gap.odd (g : Gap c j w) : w%2=1 := by
  have q := dvd_pow_self 2 g.pos.ne'
  have high := Nat.two_pow_pos c
  have p := g.raw
  have z : 3^j%2=1 := by rw [Nat.pow_mod]; simp
  have r := Nat.mul_mod (3^j) w 2
  rw [z,one_mul] at r
  omega

theorem Gap.den_unit (g : Gap c j w) (dv : d ∣ w) : ¬3 ∣ d ∧ d%2=1 ∧ 0 < d := by
  have u : ¬3 ∣ d := fun v => g.unit (v.trans dv)
  have o : d%2=1 := by
    by_contra! bad
    have t := (show 2 ∣ d by omega).trans dv
    have := g.odd
    omega
  exact ⟨u,o,by omega⟩

/-- This is the inequality U·2^(k+1)·D_c·3^h ≤ 3^L·d·2^h. -/
def Within (k L U d j w h : ℕ) :=
  2^(k+1)*U*(2^j*w)*3^h ≤ 3^L*d*2^h

theorem within_iff (g : Gap c j w) (dp : 0 < d)
    (eq : U*w=2^h*(2^(c-j)*v)*d) (k : ℕ) :
    Within k (l+h) U d j w h ↔ 2^(k+c+1)*v ≤ 3^l := by
  let Q := 2^h*d*3^h
  have p : 0 < Q := by unfold Q; positivity
  have id : 2^(k+1)*U*(2^j*w)*3^h=Q*(2^(k+c+1)*v) := by
    have b : 2^(k+c+1)=2^(k+1)*2^j*2^(c-j) := by
      rw [mul_assoc,← pow_add,Nat.add_sub_of_le g.jlt.le,← pow_add,
        show k+1+c=k+c+1 by omega]
    rw [b]
    unfold Q
    calc
      _ = 2^(k+1)*2^j*(U*w)*3^h := by ring
      _ = _ := by rw [eq]; ring
  rw [Within,id,show 3^(l+h)*d*2^h=Q*3^l by unfold Q; rw [pow_add]; ring]
  exact ⟨fun t => Nat.le_of_mul_le_mul_left t p,Nat.mul_le_mul_left _⟩

theorem Within.weaken {L : ℕ} (p : Within k L U d j w h)
    (le : 2^j'*w' ≤ 2^j*w) : Within k L U d j' w' 0 := by
  have q := Nat.pow_le_pow_left (by decide : 2≤3) h
  have v : 2^(k+1)*U*(2^j*w)*2^h ≤ 3^L*d*2^h :=
    (Nat.mul_le_mul_left _ q).trans p
  rw [Within,pow_zero,pow_zero,mul_one,mul_one]
  exact (Nat.mul_le_mul_left _ le).trans (Nat.le_of_mul_le_mul_right v (Nat.two_pow_pos _))

structure Primary (n k L c j w d t : ℕ) : Prop where
  gap : Gap c j w
  order : Order d c
  den : d ∣ w
  cop : Nat.Coprime t d
  unit : ¬3 ∣ t
  limit : Within k L (2^(c-j)*t) d j w 0
  phase : RootPhase n k L (2^(c-j)*t) d

theorem Primary.interval (p : Primary n k l c j w d t) :
    2^(k+c+1)*t*w ≤ 3^l*d := by
  have v := p.limit
  have e : 2^(k+c+1)=2^(k+1)*2^(c-j)*2^j := by
    rw [← pow_add,← pow_add,show k+1+(c-j)+j=k+c+1 by have := p.gap.jlt; omega]
  rw [Within,pow_zero,pow_zero,mul_one,mul_one] at v
  rw [e]
  linarith only [v]

theorem Primary.root (p : Primary n k l c j w d t) :
    ∃ v, 2^(c-j)*t*w=2^(c-j)*v*d ∧ Root n k l (c-j) v w := by
  obtain ⟨u,wu⟩ := p.den
  have dp := (p.gap.den_unit p.den).2.2
  have eq : 2^(c-j)*t*w=2^(c-j)*(t*u)*d := by rw [wu]; ring
  have id : 2^(c-j)*t*w=2^0*(2^(c-j)*(t*u))*d := by simpa only [pow_zero,one_mul] using eq
  have v := (within_iff (l:=l) p.gap dp id k).mp p.limit
  refine ⟨t*u,eq,p.phase.change p.gap.unit eq,p.gap.den,?_⟩
  rw [← mul_assoc,← pow_add]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (show k+1+(c-j) ≤ k+c+1 by omega))).trans v

theorem Primary.reduced (p : Primary n k l c j w d t) :
    Nat.Coprime (2^(c-j)*t) d := by
  have odd := (p.gap.den_unit p.den).2.1
  have cop := Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬2 ∣ d by omega)
  exact (cop.pow_left _).mul_left p.cop

theorem Cell.primary (p : Cell n k a c j l w x v) (o : ExactThree (x+1) h) :
    ∃ c' j' w' d t, Primary n k (l+h) c' j' w' d t ∧ c' ∣ c ∧
      2^(c'-j')*t*w=2^h*(2^(c-j)*v)*d := by
  let Y := 2^h*v
  let g := Nat.gcd Y w
  let d := w/g
  let u := Y/g
  have gp : 0 < g := Nat.gcd_pos_of_pos_right _ p.gap.wpos
  have wg : g*d=w := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have yg : g*u=Y := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have dv : d ∣ w := ⟨g,by rw [mul_comm,wg]⟩
  obtain ⟨ud,od,dp⟩ := p.gap.den_unit dv
  obtain ⟨c',ord⟩ := order_exists p.gap.pos
    (show d ∣ 2^c-1 by rw [p.gap.raw]; exact dvd_mul_of_dvd_right dv _)
  obtain ⟨j',w',q⟩ := gap_exists ord.pos
  have dc := (p.gap.order_iff ord ud).mp dv
  have small := (q.order_iff ord ud).mpr (dvd_refl c')
  obtain ⟨le,lim⟩ := q.mono p.gap dc
  let t := 2^(c-j-(c'-j'))*u
  have eq : 2^(c'-j')*t*w=2^h*(2^(c-j)*v)*d := by
    unfold t
    rw [← mul_assoc (2^(c'-j')),← pow_add,Nat.add_sub_of_le le,← wg]
    calc
      _ = 2^(c-j)*(g*u)*d := by ring
      _ = _ := by rw [yg]; unfold Y; ring
  have co : Nat.Coprime u d := Nat.coprime_div_gcd_div_gcd gp
  have cop := Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬2 ∣ d by omega)
  have ut : ¬3 ∣ t := unit_target _ (show ¬3 ∣ u from fun b =>
    unit_target h p.unit (by change 3 ∣ Y; rw [← yg]; exact dvd_mul_of_dvd_right b g))
  have r := (p.root_iff _).mpr o
  have f := (within_iff p.gap dp eq k).mpr p.small
  exact ⟨c',j',w',d,t,⟨q,ord,small,(cop.pow_left _).mul_left co,ut,f.weaken lim,
    r.change ud eq.symm⟩,dc,eq⟩

theorem Gap.unique (g : Gap c j w) (q : Gap c j' w') : j=j' ∧ w=w' := by
  have le := (g.nested q (dvd_refl _)).1
  have ge := (q.nested g (dvd_refl _)).1
  have e := g.raw.symm.trans q.raw
  rw [Nat.le_antisymm ge le] at e
  exact ⟨Nat.le_antisymm le ge,Nat.eq_of_mul_eq_mul_left (by positivity) e⟩

theorem Primary.separate (p : Primary n k l c j w d t)
    (q : Primary n k (l+h) c' j' w' d' t') (cut : c' ≤ k)
    (near : 3^h*2^((c-j)-(c'-j')) ≤ 2^(k+1)) :
    h=0 ∧ d=d' ∧ c=c' ∧ j=j' ∧ w=w' ∧ t=t' := by
  obtain ⟨v,x,pv⟩ := p.root
  obtain ⟨u,y,qu⟩ := q.root
  obtain ⟨z,e⟩ := pv.separate qu (by omega) near
  have r : 2^(c'-j')*t'*d=2^(c-j)*t*d' := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos p.gap.wpos q.gap.wpos)
    calc
      _ = 2^(c'-j')*t'*w'*w*d := by ring
      _ = 2^(c'-j')*u*w*d'*d := by rw [y]; ring
      _ = 2^(c-j)*v*w'*d'*d := by rw [e]
      _ = 2^(c-j)*v*d*w'*d' := by ring
      _ = _ := by rw [← x]; ring
  have dd : d=d' := by
    apply Nat.dvd_antisymm
    · exact p.reduced.symm.dvd_of_dvd_mul_left (by rw [← r]; exact dvd_mul_left _ _)
    exact q.reduced.symm.dvd_of_dvd_mul_left (by rw [r]; exact dvd_mul_left _ _)
  subst d'
  have cc := p.order.unique q.order
  subst c'
  obtain ⟨rfl,rfl⟩ := p.gap.unique q.gap
  have dp := (p.gap.den_unit p.den).2.2
  exact ⟨z,rfl,rfl,rfl,rfl,Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _)
    (Nat.eq_of_mul_eq_mul_right dp r.symm)⟩

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts
