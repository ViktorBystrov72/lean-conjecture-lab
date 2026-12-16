module

public import ConjectureLab.CollatzSparseValleyBatches
import Mathlib.Tactic.Linarith

/-!
# A Farey bracket in logarithmically many rounds

Each round carries out two maximal batches. Unless the target
is reached, both denominators at the end of the round are at
least the sum of the two denominators at its start.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

section
namespace Farey

variable {F : Farey} {S : Signal} {P n : ℕ}

def advance (F : Farey) (S : Signal) (P : ℕ) : Farey :=
  if F.hi S < F.lo S then (F.pushLeft S P).pushRight S P
  else (F.pushRight S P).pushLeft S P

theorem Fit.advance (v : F.Fit P) (f : S.Safe P) (short : F.q+F.r < P) :
    let G := F.advance S P
    G.Fit P ∧ (G.q+G.r < P → F.q+F.r ≤ G.q ∧ F.q+F.r ≤ G.r) := by
  unfold Farey.advance
  split
  next left =>
    obtain ⟨lv,lq,lr,lg,lh⟩ := v.push_left f
    obtain ⟨rv,rq,rr,rg,_⟩ := lv.push_right f
    refine ⟨rv,?_⟩
    intro small
    have t : (F.pushLeft S P).q+(F.pushLeft S P).r < P := by omega
    have a := lg short left
    have b := rg t (lh t)
    omega
  next right =>
    obtain ⟨rv,rq,rr,rg,rh⟩ := v.push_right f
    obtain ⟨lv,lq,lr,lg,_⟩ := rv.push_left f
    refine ⟨lv,?_⟩
    intro small
    have t : (F.pushRight S P).q+(F.pushRight S P).r < P := by omega
    have a := rg short (lt_of_le_of_ne (le_of_not_gt right) (v.no_tie f short))
    have b := lg t (rh t)
    omega

def refine (S : Signal) (P : ℕ) : ℕ → Farey → Farey
  | 0, F => F
  | n+1, F => if P ≤ F.q+F.r then F else refine S P n (F.advance S P)

theorem refine_done (done : P ≤ F.q+F.r) (S : Signal) (n : ℕ) :
    refine S P n F = F := by
  cases n with
  | zero => rfl
  | succ => rw [refine,ite_eq_left done]

theorem Fit.refined (v : F.Fit P) (f : S.Safe P) (room : P ≤ 2^n*(F.q+F.r)) :
    (refine S P n F).Covers P := by
  induction n generalizing F with
  | zero =>
    rw [pow_zero,one_mul] at room
    exact ⟨v.toValid,room,v.leftShort,v.rightShort⟩
  | succ n ih =>
    rw [refine]
    split
    next done => exact ⟨v.toValid,done,v.leftShort,v.rightShort⟩
    next short =>
      obtain ⟨a,g⟩ := v.advance f (lt_of_not_ge short)
      rcases le_or_gt P ((F.advance S P).q+(F.advance S P).r) with yes|no
      · rw [refine_done yes]
        exact ⟨a.toValid,yes,a.leftShort,a.rightShort⟩
      apply ih a
      rw [pow_succ,mul_assoc] at room
      obtain ⟨l,r⟩ := g no
      exact room.trans (Nat.mul_le_mul_left _ (by omega))

def quick (P : ℕ) := refine (Signal.make P) P (Nat.clog 2 P) initial

theorem quick_covers (long : 1 < P) : (quick P).Covers P := by
  have a : initial.Fit P := ⟨initial_valid,long,long⟩
  apply a.refined (Signal.safe P)
  exact (Nat.le_pow_clog (by decide) P).trans
    (Nat.le_mul_of_pos_right _ (Nat.add_pos_left initial_valid.qpos _))

end Farey
namespace Farey

variable {F G : Farey} {P : ℕ}

theorem Covers.denom (v : F.Covers P) (w : G.Covers P) : F.q ∣ G.q := by
  have a := v.below w.qpos (w.leftShort.trans_le v.span) w.left
  have b := w.below v.qpos (v.leftShort.trans_le w.span) v.left
  apply v.resonance (u:=G.a) (B:=0)
  rw [zero_mul,add_zero]
  linarith only [a,b]

theorem Covers.right_ge (v : F.Covers P) (w : G.Covers P) (eq : F.q=G.q) (ea : F.a=G.a) :
    G.r ≤ F.r := by
  by_contra! bad
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le bad.le
  have a := w.det
  rw [← eq,← ea,hj] at a
  have d : F.q ∣ j := v.resonance (u:=G.b) (B:=F.b) (by linarith only [a,v.det])
  have l := Nat.le_of_dvd (show 0 < j by omega) d
  have r := w.rightShort
  have s := v.span
  omega

theorem Covers.unique (v : F.Covers P) (w : G.Covers P) : F=G := by
  have eq := Nat.dvd_antisymm (v.denom w) (w.denom v)
  have ea : F.a=G.a := by
    have a := v.below w.qpos (w.leftShort.trans_le v.span) w.left
    have b := w.below v.qpos (v.leftShort.trans_le w.span) v.left
    rw [← eq] at a b
    exact Nat.eq_of_mul_eq_mul_left v.qpos (by linarith only [a,b])
  have er := (w.right_ge v eq.symm ea.symm).antisymm (v.right_ge w eq ea)
  have eb : F.b=G.b := by
    have d := w.det
    rw [← eq,← ea,← er] at d
    exact Nat.eq_of_mul_eq_mul_left v.qpos (v.det.trans d.symm)
  cases F
  cases G
  simp only [Farey.mk.injEq]
  exact ⟨eq,ea,er,eb⟩

theorem quick_eq (long : 1 < P) : quick P = forLength P :=
  (quick_covers long).unique (covers long)

end Farey

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
