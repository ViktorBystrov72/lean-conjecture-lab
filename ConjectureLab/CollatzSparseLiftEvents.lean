module

public import ConjectureLab.CollatzSparseWindowCount
public import ConjectureLab.CollatzCoalescenceProgressions
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A lifting criterion for a prescribed two-run excess

A small odd residue u at depth a specifies an n-bit input with
the exact pair lengths a, 1 and n+k+1-a. Avoiding one lift
makes the input plus one prime to 3.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts

open Frontier Finset

noncomputable section

variable {n m a b c x y z k h i j u v s t r d q w : ℕ}

/-- An event in the width variable n. Its period divides 2·3^a. -/
def Good (n k a : ℕ) : Prop :=
  ∃ u : ℕ, u%2=1 ∧ 3^a < 2^(k+3)*u ∧ 2^(k+2)*u < 3^a ∧
    2^(n+k+2)*u ≡ 2^a [MOD 3^a] ∧ ¬2^(n+k+2)*u ≡ 2^a [MOD 3^(a+1)]

structure Exact (n k a x : ℕ) : Prop where
  hi : 2^n < 2*(x+1)
  ex : Excess n k x a 1
  prim : ¬3 ∣ x+1
  length : trailing (orbit shortcut (a+1) x+1) = n+k+1-a

theorem Good.widths (g : Good n k a) (room : a+2 ≤ n) :
    ∃ u X : ℕ, u%2=1 ∧ 2^(n+k+2)*u=2^a+3^a*X ∧ ¬3 ∣ X ∧
      2^n < 2*X ∧ X ≤ 2^n := by
  obtain ⟨u,odd,left,right,yes,no⟩ := g
  have p : 0 < u := by omega
  have size : 2^a ≤ 2^(n+k+2)*u :=
    (Nat.pow_le_pow_right (by decide) (by omega)).trans (Nat.le_mul_of_pos_right _ p)
  obtain ⟨X,h⟩ := (Nat.modEq_iff_exists_eq_add size).mp yes.symm
  refine ⟨u,X,odd,h,?_,?_,?_⟩
  · intro bad
    obtain ⟨w,rfl⟩ := bad
    rw [h,← mul_assoc,← pow_succ] at no
    exact no (Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _))
  · have t := Nat.mul_le_mul_left (2^n) left
    have high := Nat.pow_lt_pow_right (by decide : 1 < 2) (show a+1<n by omega)
    rw [pow_succ] at high
    rw [← mul_assoc,← pow_add,show n+(k+3)=n+k+2+1 by omega,pow_succ] at t
    apply Nat.lt_of_mul_lt_mul_left (a:=3^a)
    linarith only [t,high,h]
  have t := Nat.mul_lt_mul_of_pos_left right (Nat.two_pow_pos n)
  rw [← mul_assoc,← pow_add,show n+(k+2)=n+k+2 by omega,h] at t
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3:ℕ)^a)
  linarith only [t,Nat.two_pow_pos a]

theorem Good.realize (g : Good n k a) (room : a+2 ≤ n) : ∃ x, Exact n k a x := by
  obtain ⟨u,X,odd,h,prim,top,hi⟩ := g.widths room
  have small : 2 ≤ (2:ℕ)^n := (show 2=(2:ℕ)^1 by simp).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  let x := X-1
  have xe : x+1=X := Nat.sub_add_cancel (by omega)
  let b := n+k+1-a
  have eq : n+k+2=a+1+b := by unfold b; omega
  let y := 2^b*u-1
  have ye : y+1=2^b*u := Nat.sub_add_cancel (show 0 < 2^b*u by
    have : 0 < u := by omega
    positivity)
  have form : 2^a*(2^1*y+1)=3^a*(x+1) := by
    rw [eq,pow_add,pow_succ 2 a,mul_assoc _ (2^b),← ye] at h
    rw [xe,pow_one]
    linarith only [h]
  obtain ⟨run,endEq⟩ := Piece.of_formula form
  have d : 2^b ∣ orbit shortcut (a+1) x+1 := ⟨u,by rwa [endEq]⟩
  refine ⟨x,by rwa [xe],⟨by omega,by omega,by decide,run,b,by unfold b; omega,d⟩,?_,?_⟩
  · rwa [xe]
  rw [endEq]
  exact (split_eq ye odd).1

theorem Exact.counted (g : Exact n k a x) :
    x ∈ catalog n k ∧ x ∈ upperHalf n k ∧ (jump x).ones=a ∧
      (jump x).zeros=1 ∧ (jump x).ones+trailing ((jump x).next+1)=n+k+1 := by
  have e := g.ex
  have an := e.bits.2.1
  refine ⟨mem_catalog.mpr ⟨g.prim,a,1,e⟩,mem_filter.mpr ⟨mem_starts.mpr ⟨a,1,e⟩,g.hi.le⟩,?_⟩
  rw [e.jump_eq]
  refine ⟨rfl,rfl,?_⟩
  change a+trailing (orbit shortcut (a+1) x+1)=n+k+1
  rw [g.length,Nat.add_sub_of_le (by omega)]

theorem Good.periodic (g : Good n k a) (same : n ≡ m [MOD Frontier.period a]) : Good m k a := by
  have p := ((Coalescence.phase_eq (by decide : ¬3 ∣ 1)).mpr
    ((same.add_right k).add_right 2))
  rw [mul_one,mul_one] at p
  obtain ⟨u,odd,lo,hi,yes,no⟩ := g
  have e := p.mul_right u
  exact ⟨u,odd,lo,hi,(e.symm.of_dvd (pow_dvd_pow 3 (Nat.le_succ _))).trans yes,
    fun bad => no (e.trans bad)⟩

theorem Good.shift (g : Good n k a) (le : a ≤ s) (j : ℕ) :
    Good (n+Frontier.period s*j) k a := by
  have d : Frontier.period a ∣ Frontier.period s := Nat.mul_dvd_mul_left 2 (pow_dvd_pow 3 le)
  exact g.periodic (Nat.left_modEq_add_iff.mpr (d.trans (dvd_mul_right _ _)))

theorem Good.separate (f : Good n k a) (g : Good n k (a+h))
    (near : 3^h ≤ 2^(k+2)) : h=0 := by
  obtain ⟨u,ou,_,hu,eu,_⟩ := f
  obtain ⟨v,ov,_,hv,ev,_⟩ := g
  have t := ev.of_dvd (pow_dvd_pow 3 (Nat.le_add_right a h))
  rw [pow_add 2 a] at t
  have w := t.trans (eu.mul_right (2^h)).symm
  rw [mul_assoc] at w
  have eq : v ≡ u*2^h [MOD 3^a] :=
    w.cancel_left_of_coprime (Routing.pow32 _ _)
  have up : v < 3^a := by
    rw [pow_add 3 a] at hv
    apply Nat.lt_of_mul_lt_mul_left (a:=2^(k+2))
    exact hv.trans_le (by rw [mul_comm]; exact Nat.mul_le_mul_right _ near)
  have u1 : u*2^h < 3^a := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (by decide : 2≤3) h).trans near)).trans_lt hu
  have p := eq.eq_of_lt_of_lt up u1
  by_contra! pos
  have z : 2 ∣ v := by rw [p]; exact dvd_mul_of_dvd_right (dvd_pow_self 2 pos) _
  omega

def exactStarts (n k : ℕ) :=
  (upperHalf n k).filter fun x =>
    2^n < 2*(x+1) ∧ ¬3 ∣ x+1 ∧ (jump x).zeros=1 ∧
      (jump x).ones+trailing ((jump x).next+1)=n+k+1

theorem Exact.mem (e : Exact n k a x) : x ∈ exactStarts n k :=
  mem_filter.mpr ⟨e.counted.2.1,e.hi,e.prim,e.counted.2.2.2⟩

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts
