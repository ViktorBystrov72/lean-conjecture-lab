module

public import ConjectureLab.CollatzGapImbalance
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A repeatable difference with one odd input per path per block
-/

@[expose] public section
namespace ConjectureLab.Collatz.LongGap

open Partners Filter

noncomputable section

variable {L t a h g : ℕ}

/-- The difference returns, while the individual endpoints can change. -/
structure RepeatGap (L h g : ℕ) : Prop where
  length : 2 ≤ L
  positive : 0 < h
  period : (2^L-3)*g+1 = 3^h

theorem exists_gap (l : 2 ≤ L) : ∃ h ≤ 2^L, ∃ g, RepeatGap L h g := by
  let D := 2^L-3
  have y := Nat.pow_le_pow_right (by decide : 0 < 2) l
  have q : 0 < D := by unfold D; omega
  have c : Nat.Coprime 3 D := by
    have u := Nat.prime_three.coprime_iff_not_dvd.mp
      ((show Nat.Coprime 3 2 by decide).pow_right L)
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    unfold D
    omega
  have u := Nat.ModEq.pow_totient c
  obtain ⟨g,e⟩ := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0 < 3))).mp u.symm
  refine ⟨D.totient,(Nat.totient_le _).trans (Nat.sub_le _ _),g,l,Nat.totient_pos.mpr q,?_⟩
  exact (congrArg (·+1) e.symm).trans (Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide)))

theorem RepeatGap.unit (w : RepeatGap L h g) : ¬3 ∣ g := by
  intro z
  have a := dvd_mul_of_dvd_right z (2^L-3)
  have b := dvd_pow_self 3 w.positive.ne'
  have c := w.period
  omega

theorem RepeatGap.seed (w : RepeatGap L h g) :
    ∃ t a, a ≤ 504*h ∧ Pair t a h g := by
  have r : 0 < g := Nat.pos_of_ne_zero (fun e => w.unit (by rw [e]; exact dvd_zero _))
  have y := Nat.pow_le_pow_right (by decide : 0 < 2) w.length
  have l := Nat.le_mul_of_pos_left g (by omega : 0 < 2^L-3)
  have s : g+1 ≤ 3^h := (Nat.add_le_add_right l 1).trans_eq w.period
  have f := imbalance r w.unit (k:=4*h) ((Nat.mul_le_mul_left _ s).trans_eq (mul_comm _ _))
  rwa [← mul_assoc,show (126:ℕ)*4=504 by rfl] at f

theorem RepeatGap.turn (w : RepeatGap L h g) (p : Pair t a h g) :
    Pair (t+L) (a+1) h g := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := w.length; omega : L ≠ 0)
  have y := Nat.pow_le_pow_right (by decide : 0 < 2) w.length
  have f : 2*(2^r*g)+1 = 3*g+3^h := by
    rw [← mul_assoc,← pow_succ',← w.period,← add_assoc,← add_mul,Nat.add_sub_of_le (by omega)]
  rw [show t+(r+1)=t+1+r by omega]
  exact Pair.halves r (p.both f)

theorem RepeatGap.iterate (w : RepeatGap L h g) (p : Pair t a h g) (j : ℕ) :
    Pair (t+L*j) (a+j) h g := by
  induction j with
  | zero => simpa using p
  | succ j ih =>
    rw [Nat.mul_succ,← add_assoc]
    exact w.turn ih

end
end ConjectureLab.Collatz.LongGap
