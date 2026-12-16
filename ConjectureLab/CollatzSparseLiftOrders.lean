module

public import ConjectureLab.CollatzSparseLiftGroups
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choosing the least intervening zero length

The reduced denominator determines an order. All admissible zero
lengths are multiples of this order. Comparing their powers of two
gives the unique case of a tie in a group.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts

open Frontier Finset

noncomputable section

variable {n m a b c x y z k h i j u v s t r d q w : ℕ}

variable {l U W U' W' c' j' w' e' : ℕ}

/-- The elementary order relation, including order one at modulus one. -/
structure Order (d c : ℕ) : Prop where
  pos : 0 < c
  dvd : ∀ i : ℕ, d ∣ 2^i-1 ↔ c ∣ i

theorem order_exists (p : 0 < c) (div : d ∣ 2^c-1) : ∃ r, Order d r := by
  let P := fun i : ℕ => 0 < i ∧ d ∣ 2^i-1
  have ex : ∃ i, P i := ⟨c,p,div⟩
  let r := Nat.find ex
  obtain ⟨rp,ok⟩ : P r := Nat.find_spec ex
  refine ⟨r,rp,fun i => ⟨fun h => ?_,fun h =>
    ok.trans ((Nat.pow_sub_one_dvd_pow_sub_one_iff (by decide : 1<2)).mpr h)⟩⟩
  have v := Nat.dvd_gcd ok h
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at v
  have g : 0 < Nat.gcd r i := Nat.gcd_pos_of_pos_left _ rp
  have lo : r ≤ Nat.gcd r i := Nat.find_min' ex ⟨g,v⟩
  have hi := Nat.le_of_dvd rp (Nat.gcd_dvd_left r i)
  exact (show r=Nat.gcd r i by omega) ▸ Nat.gcd_dvd_right r i

theorem Order.unique (o : Order d c) (p : Order d c') : c=c' := by
  exact Nat.dvd_antisymm ((o.dvd _).mp ((p.dvd _).mpr (dvd_refl _)))
    ((p.dvd _).mp ((o.dvd _).mpr (dvd_refl _)))

theorem Gap.coprime (g : Gap c j w) : Nat.Coprime 3 w :=
  Nat.prime_three.coprime_iff_not_dvd.mpr g.unit

theorem Gap.order_iff (g : Gap c j w) (o : Order d r) (p : ¬3 ∣ d) :
    d ∣ w ↔ r ∣ c := by
  rw [← o.dvd c,g.raw]
  exact ⟨fun h => dvd_mul_of_dvd_right h _,
    ((Nat.prime_three.coprime_iff_not_dvd.mpr p).symm.pow_right _).dvd_of_dvd_mul_left⟩

theorem Gap.wpos (g : Gap c j w) : 0 < w := by have := g.unit; omega

theorem Gap.nested (g : Gap c j w) (p : Gap c' j' w') (dv : c ∣ c') :
    j ≤ j' ∧ w ∣ w' := by
  have v := (Nat.pow_sub_one_dvd_pow_sub_one_iff (by decide : 1 < 2)).mpr dv
  rw [g.raw,p.raw] at v
  have low := (p.coprime.pow_left j).dvd_of_dvd_mul_right ((dvd_mul_right _ _).trans v)
  exact ⟨(Nat.pow_dvd_pow_iff_le_right (by decide : 1<3)).mp low,
    (g.coprime.symm.pow_right j').dvd_of_dvd_mul_left ((dvd_mul_left _ _).trans v)⟩

theorem quotient_lt (c h : ℕ) (p : 0 < c) :
    2^(c+h)-1 < (2^c-1)*2^(h+1) := by
  have le : 2 ≤ 2^c := Nat.one_lt_pow p.ne' (by decide)
  have q := Nat.mul_le_mul_right (2^h) le
  have hp : 0 < (2:ℕ)^(c+h) := by positivity
  have t := Nat.sub_add_cancel (Nat.two_pow_pos c)
  have v := Nat.sub_add_cancel hp
  rw [pow_add] at v ⊢
  rw [pow_succ 2 h]
  have e := congrArg (· * 2^h) t
  linarith only [e,v,q]

theorem Gap.index_jump (g : Gap c j w) (p : Gap c' j' w') (dv : c ∣ c') :
    3^(j'-j) < 2^(c'-c+1) := by
  obtain ⟨jl,wd⟩ := g.nested p dv
  have cl := Nat.le_of_dvd p.pos dv
  have hi := quotient_lt c (c'-c) g.pos
  rw [Nat.add_sub_of_le cl,p.raw,g.raw] at hi
  apply Nat.lt_of_mul_lt_mul_left (a:=3^j*w)
  apply lt_of_le_of_lt _ hi
  rw [mul_right_comm,← pow_add,Nat.add_sub_of_le jl]
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd p.wpos wd)

theorem Gap.mono (g : Gap c j w) (p : Gap c' j' w') (dv : c ∣ c') :
    c-j ≤ c'-j' ∧ 2^j*w ≤ 2^j'*w' := by
  obtain ⟨jl,wd⟩ := g.nested p dv
  have lo := Nat.le_of_dvd p.pos dv
  have up := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((Nat.pow_le_pow_left (by decide : 2≤3) _).trans_lt (g.index_jump p dv))
  exact ⟨by omega,Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) jl)
    (Nat.le_of_dvd p.wpos wd)⟩

theorem Gap.tie (g : Gap c j w) (p : Gap c' j' w') (dv : c ∣ c')
    (same : c-j=c'-j') : c=c' ∨ c=1 ∧ c'=2 := by
  have le := Nat.le_of_dvd p.pos dv
  have j1 := g.jlt
  have j2 := p.jlt
  have hi := g.index_jump p dv
  rw [show j'-j=c'-c by omega] at hi
  have short : c'-c < 2 := by
    by_contra! bad
    obtain ⟨h,step⟩ := Nat.exists_eq_add_of_le bad
    rw [step,pow_add 3 2,pow_succ 2 (2+h),pow_add 2 2] at hi
    have := Nat.pow_le_pow_left (by decide : 2≤3) h
    omega
  rcases le.eq_or_lt with eq|lt
  · exact Or.inl eq
  have v := Nat.dvd_sub dv (dvd_refl c)
  rw [show c'-c=1 by omega] at v
  have := Nat.eq_one_of_dvd_one v
  exact Or.inr ⟨by omega,by omega⟩

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts
