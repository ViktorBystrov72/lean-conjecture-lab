module

public import ConjectureLab.CollatzSparseLiftMembers
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact tied starts in one group

The only possible double maximum comes from zero lengths one and
two. The extra source occurs precisely when the first one is in
the lower half. Both ordinary first visits reduce to one query.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts

open Frontier Finset

noncomputable section

variable {n m a b c x y z k h i j u v s t r d q w : ℕ}

variable {L : ℕ}

theorem gap_one : Gap 1 0 1 := ⟨by decide,by decide,by decide⟩
theorem gap_two : Gap 2 1 1 := ⟨by decide,by decide,by decide⟩

theorem double_admission (k L d t : ℕ) :
    Admits k L 1 0 d t 2 1 1 0 ↔ Within (k+1) L (2^(1-0)*t) d 0 1 0 := by
  have v : 2-1+0 ≤ 1-0+trailing t := by omega
  rw [Admits,and_iff_right (one_dvd _),and_iff_right v,Within,Within,
    pow_succ 2 (k+1)]
  ring_nf

theorem twin_iff (p : Primary n k L 1 0 1 d t) (m : Member n k L 1 0 d t 1 0 1 0 x v)
    (room : L+3 ≤ n) :
    (∃ y u, Member n k L 1 0 d t 2 1 1 0 y u) ↔ 2*(x+1) ≤ 2^n := by
  have v1 := (m.record p (by omega)).2.2.2
  rw [← admitted_iff p gap_two (by omega),double_admission]
  exact ⟨fun ok => le_of_not_gt fun hi => v1.mp hi ok,fun lo => by
    by_contra no
    exact lo.not_gt (v1.mpr no)⟩

theorem twin_eq (p : Primary n k L 1 0 1 d t) (m : Member n k L 1 0 d t 1 0 1 0 x v)
    (q : Member n k L 1 0 d t 2 1 1 0 y u) :
    y=2*x+1 ∧ u=v := by
  have cross := q.cross.symm.trans m.cross
  have dp := (p.gap.den_unit p.den).2.2
  have uv := Nat.eq_of_mul_eq_mul_right dp cross
  norm_num at uv
  subst u
  have e := m.data.eq
  have f := q.data.eq
  rw [Nat.sub_zero,zero_add,mul_one] at e
  rw [Nat.sub_zero,add_comm 1 L,mul_one,pow_succ 2 L,
    show n+k+1+2=n+k+1+1+1 by omega,pow_succ 2 (n+k+1+1)] at f
  have r : 3^L*(y+1)=3^L*(2*x+1+1) := by linarith only [e,f]
  exact ⟨Nat.succ.inj (Nat.eq_of_mul_eq_mul_left (by positivity) r),rfl⟩

theorem lower_large (m : Member n k L 1 0 d t 1 0 1 0 x v) (room : 2*L ≤ n) :
    2 < x := by
  have e := m.data.eq
  rw [Nat.sub_zero,zero_add,mul_one] at e
  have vp : 0 < v := by have := m.data.unit; omega
  have l : 4*3^L ≤ 2^(n+k+1+1)*v := by
    apply le_trans _ (Nat.le_mul_of_pos_right _ vp)
    apply (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) L)).trans
    rw [show 4=(2:ℕ)^2 by rfl,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have t := Nat.pow_le_pow_left (by decide : 2≤3) L
  have u := m.data.realize.1.source_odd
  by_contra! bad
  rw [show x=1 by omega] at e
  linarith only [e,l,t,show 0 < (3:ℕ)^L by positivity]

theorem twin_clock (p : Primary n k L 1 0 1 d t) (m : Member n k L 1 0 d t 1 0 1 0 x v)
    (q : Member n k L 1 0 d t 2 1 1 0 y u) (room : 2*L ≤ n) (D : ℕ) :
    y=2*x+1 ∧ (jump y).ones+trailing ((jump y).next+1) =
      (jump x).ones+trailing ((jump x).next+1) ∧
      (Delays.Arrival y D ↔ ∃ r, Delays.Arrival x r ∧ D=r+1) := by
  obtain ⟨eq,uv⟩ := twin_eq p m q
  refine ⟨eq,by rw [q.data.total.2.2,m.data.total.2.2,uv],?_⟩
  have hi := lower_large m room
  have odd := q.data.realize.1.source_odd
  rw [drop_two (by omega) odd q.data.total.2.1.ge,show y/2=x by omega]

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts
