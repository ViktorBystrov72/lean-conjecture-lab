module

public import ConjectureLab.CollatzSparseValleySignal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Batching consecutive mediants in either direction

A batch replaces one endpoint with itself plus i copies of
the other endpoint. Both the denominator and the strict sign
condition impose integer upper bounds on i. If the sum of
denominators is still too small, the next batch in the
opposite direction must increase its denominator.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

section
namespace Signal

variable {q r l h P i : ℕ}

def steps (P q r l h : ℕ) := min ((P-1-q)/r) ((l-1)/h)

theorem steps_iff (short : q < P) (pr : 0 < r) (pl : 0 < l) (ph : 0 < h) :
    i ≤ steps P q r l h ↔ q+i*r < P ∧ i*h < l := by
  rw [steps,le_min_iff,Nat.le_div_iff_mul_le pr,Nat.le_div_iff_mul_le ph]
  omega

theorem steps_spec (short : q < P) (pr : 0 < r) (pl : 0 < l) (ph : 0 < h) :
    let n := steps P q r l h
    q+n*r < P ∧ n*h < l ∧ (q+n*r+r < P → l ≤ n*h+h) ∧
      (q+r < P → h < l → r ≤ n*r) := by
  have main := (steps_iff short pr pl ph).mp le_rfl
  refine ⟨main.1,main.2,?_,?_⟩
  · intro lt
    by_contra! bad
    have impossible := (steps_iff (i:=steps P q r l h+1) short pr pl ph).mpr
      (by rw [Nat.add_mul,Nat.add_mul,one_mul,one_mul]; omega)
    omega
  intro small enough
  have one := (steps_iff (i:=1) short pr pl ph).mpr (by simpa only [one_mul] using And.intro small enough)
  exact Nat.le_mul_of_pos_left _ one

end Signal

namespace Farey

variable {F : Farey} {S : Signal} {P : ℕ}

def lo (F : Farey) (S : Signal) := S.delta F.q F.a

def hi (F : Farey) (S : Signal) := F.b*S.W-F.r*S.H

def pushLeft (F : Farey) (S : Signal) (P : ℕ) : Farey :=
  let i := Signal.steps P F.q F.r (F.lo S) (F.hi S)
  ⟨F.q+i*F.r,F.a+i*F.b,F.r,F.b⟩

def pushRight (F : Farey) (S : Signal) (P : ℕ) : Farey :=
  let i := Signal.steps P F.r F.q (F.hi S) (F.lo S)
  ⟨F.q,F.a,F.r+i*F.q,F.b+i*F.a⟩

structure Fit (F : Farey) (P : ℕ) : Prop extends F.Valid where
  leftShort : F.q < P
  rightShort : F.r < P

theorem Fit.margins (v : F.Fit P) (f : S.Safe P) :
    0 < F.lo S ∧ 0 < F.hi S ∧
    F.lo S+F.a*S.W = F.q*S.H ∧ F.hi S+F.r*S.H = F.b*S.W := by
  have l := f.below v.qpos v.leftShort.le (Markers.binary_longer v.left).le v.left
  have h := f.above v.pos v.rightShort.le v.right
  exact ⟨Nat.sub_pos_of_lt l,Nat.sub_pos_of_lt h,
    Nat.sub_add_cancel l.le,Nat.sub_add_cancel h.le⟩

theorem Fit.no_tie (v : F.Fit P) (f : S.Safe P) (short : F.q+F.r < P) :
    F.lo S ≠ F.hi S := by
  have a := Markers.binary_longer v.left
  have g := f.sign (Nat.add_pos_left v.qpos F.r) short.le (Nat.add_le_add a.le v.small)
  obtain ⟨_,_,l,h⟩ := v.margins f
  intro tie
  have eq : (F.q+F.r)*S.H=(F.a+F.b)*S.W := by
    rw [add_mul,add_mul]
    omega
  rcases lt_or_gt_of_ne (Markers.powers_ne (Nat.add_pos_left v.qpos F.r) (F.a+F.b)) with s|s
  · exact (g.1.mp s).ne eq.symm
  exact (g.2.mp s).ne eq

end Farey
namespace Farey

variable {F : Farey} {S : Signal} {P : ℕ}

theorem Fit.push_left (v : F.Fit P) (f : S.Safe P) :
    let L := F.pushLeft S P
    L.Fit P ∧ F.q ≤ L.q ∧ F.r = L.r ∧
      (F.q+F.r < P → F.hi S < F.lo S → F.q+F.r ≤ L.q) ∧
      (L.q+L.r < P → L.lo S < L.hi S) := by
  let i := Signal.steps P F.q F.r (F.lo S) (F.hi S)
  let L := F.pushLeft S P
  obtain ⟨pl,ph,el,eh⟩ := v.margins f
  obtain ⟨small,keep,last,grow⟩ := Signal.steps_spec v.leftShort v.pos pl ph
  have c : (F.a+i*F.b)*S.W < (F.q+i*F.r)*S.H := by
    change i*F.hi S < F.lo S at keep
    linarith only [el,congrArg (fun m => i*m) eh,keep]
  have d := Nat.add_le_add (Markers.binary_longer v.left).le (Nat.mul_le_mul_left i v.small)
  have a : L.Fit P := by
    refine ⟨⟨(f.sign (Nat.add_pos_left v.qpos (i*F.r)) small.le d).1.mpr c,
      v.right,?_,v.pos,v.small⟩,small,v.rightShort⟩
    change (F.q+i*F.r)*F.b=F.r*(F.a+i*F.b)+1
    linarith only [v.det]
  refine ⟨a,Nat.le_add_right _ _,rfl,fun s h => Nat.add_le_add_left (grow s h) _,?_⟩
  intro short
  have ne := a.no_tie f short
  have eq := (a.margins f).2.2.1
  change L.lo S + (F.a+i*F.b)*S.W = (F.q+i*F.r)*S.H at eq
  have t : F.lo S ≤ i*F.hi S+F.hi S := last short
  apply lt_of_le_of_ne _ ne
  change L.lo S ≤ F.hi S
  linarith only [el,congrArg (fun m => i*m) eh,eq,t]

theorem Fit.push_right (v : F.Fit P) (f : S.Safe P) :
    let R := F.pushRight S P
    R.Fit P ∧ F.q = R.q ∧ F.r ≤ R.r ∧
      (F.q+F.r < P → F.lo S < F.hi S → F.q+F.r ≤ R.r) ∧
      (R.q+R.r < P → R.hi S < R.lo S) := by
  let i := Signal.steps P F.r F.q (F.hi S) (F.lo S)
  let R := F.pushRight S P
  obtain ⟨pl,ph,el,eh⟩ := v.margins f
  obtain ⟨small,keep,last,grow⟩ := Signal.steps_spec v.rightShort v.qpos ph pl
  have c : (F.r+i*F.q)*S.H < (F.b+i*F.a)*S.W := by
    change i*F.lo S < F.hi S at keep
    linarith only [eh,congrArg (fun m => i*m) el,keep]
  have d := Nat.add_le_add v.small (Nat.mul_le_mul_left i (Markers.binary_longer v.left).le)
  have a : R.Fit P := by
    refine ⟨⟨v.left,(f.sign (Nat.add_pos_left v.pos (i*F.q)) small.le d).2.mpr c,
      ?_,Nat.add_pos_left v.pos _,d⟩,v.leftShort,small⟩
    change F.q*(F.b+i*F.a)=(F.r+i*F.q)*F.a+1
    linarith only [v.det]
  refine ⟨a,rfl,Nat.le_add_right _ _,?_,?_⟩
  · intro s h
    rw [Nat.add_comm] at s ⊢
    exact Nat.add_le_add_left (grow s h) _
  intro short
  have ne := (a.no_tie f short).symm
  have eq := (a.margins f).2.2.2
  change R.hi S + (F.r+i*F.q)*S.H = (F.b+i*F.a)*S.W at eq
  have t : F.hi S ≤ i*F.lo S+F.lo S := last (by
    change F.q+(F.r+i*F.q) < P at short
    change F.r+i*F.q+F.q < P
    omega)
  apply lt_of_le_of_ne _ ne
  change R.hi S ≤ F.lo S
  linarith only [eh,congrArg (fun m => i*m) el,eq,t]

end Farey

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
