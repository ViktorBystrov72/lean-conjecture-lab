module

public import ConjectureLab.CollatzSparseLiftDouble
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primitive width classes and separation between different zero lengths

A root at level l is represented by the rational U/W with W a unit
at 3. We clear all denominators. The common power of two in the
cross products improves the separation as the zero lengths vary.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts

open Frontier Finset

noncomputable section

variable {n m a b c x y z k h i j u v s t r d q w : ℕ}

variable {U W V Z p e f l : ℕ}

/-- The exact congruence for a primitive group of starts. -/
structure RootPhase (n k l U W : ℕ) : Prop where
  unit : ¬3 ∣ W
  yes : 2^(n+k+1)*U ≡ 2^l*W [MOD 3^l]
  no : ¬2^(n+k+1)*U ≡ 2^l*W [MOD 3^(l+1)]

theorem RootPhase.cross (r : RootPhase n k l U W) (t : RootPhase n k (l+h) V Z) :
    V*W ≡ 2^h*U*Z [MOD 3^l] := by
  have q := (t.yes.of_dvd (pow_dvd_pow 3 (Nat.le_add_right l h))).mul_right W
  have b := (r.yes.mul_left (2^h)).mul_right Z
  rw [pow_add 2 l,show 2^l*2^h*Z*W=2^h*(2^l*W)*Z by ring] at q
  have c := q.trans b.symm
  rw [mul_assoc,show 2^h*(2^(n+k+1)*U)*Z=2^(n+k+1)*(2^h*U*Z) by ring] at c
  exact c.cancel_left_of_coprime (Routing.pow32 _ _)

theorem RootPhase.same_level (r : RootPhase n k l U W) (t : RootPhase n k (l+h) V Z)
    (eq : V*W=2^h*U*Z) : h=0 := by
  by_contra! pos
  have q := (t.yes.of_dvd (pow_dvd_pow 3 (show l+1 ≤ l+h by omega))).mul_right W
  rw [mul_assoc (2^(n+k+1)),eq,pow_add 2 l,
    show 2^(n+k+1)*(2^h*U*Z)=2^h*Z*(2^(n+k+1)*U) by ring,
    show 2^l*2^h*Z*W=2^h*Z*(2^l*W) by ring] at q
  exact r.no (q.cancel_left_of_coprime
    ((Nat.prime_three.coprime_iff_not_dvd.mpr (unit_target h t.unit)).pow_left _))

theorem RootPhase.align (r : RootPhase n k l U W) (t : RootPhase n k (l+h) V Z)
    (x : 2^p ∣ V*W) (y : 2^p ∣ 2^h*U*Z)
    (small : V*W < 3^l*2^p) (short : 2^h*U*Z < 3^l*2^p) :
    h=0 ∧ V*W=U*Z := by
  have v := (Nat.modEq_zero_iff_dvd.mpr x).trans (Nat.modEq_zero_iff_dvd.mpr y).symm
  have m := (Nat.modEq_and_modEq_iff_modEq_mul (Routing.pow32 _ _)).mp ⟨r.cross t,v⟩
  have eq := m.eq_of_lt_of_lt small short
  have z := r.same_level t eq
  exact ⟨z,by simpa only [z,pow_zero,one_mul] using eq⟩

/-- The phase 2^e v / w with a short numerator. -/
structure Root (n k l e v w : ℕ) : Prop where
  phase : RootPhase n k l (2^e*v) w
  den : w < 2^e
  size : 2^(k+1)*(2^e*v) ≤ 3^l

theorem Root.small (r : Root n k (l+h) f u Z)
    (den : W < 2^e) (near : 3^h*2^(e-f) ≤ 2^(k+1)) :
    2^f*u*W < 3^l*2^(min f (h+e)) := by
  let p := min f (h+e)
  have t := Nat.pow_le_pow_right (by decide : 0 < 2) (show e ≤ e-f+p by unfold p; omega)
  rw [pow_add] at t
  have up : 3^h*2^e ≤ 2^(k+1)*2^p := by
    apply (Nat.mul_le_mul_left _ t).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ near
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(k+1))
  rw [← mul_assoc]
  calc
    _ ≤ 3^(l+h)*W := Nat.mul_le_mul_right _ r.size
    _ < 3^(l+h)*2^e := Nat.mul_lt_mul_of_pos_left den (by positivity)
    _ ≤ _ := by
      rw [pow_add 3 l,mul_assoc,mul_left_comm (2^(k+1))]
      exact Nat.mul_le_mul_left _ up

theorem Root.short (r : Root n k l e v W) (den : Z < 2^f) (cut : f ≤ k)
    (near : 3^h*2^(e-f) ≤ 2^(k+1)) :
    2^h*(2^e*v)*Z < 3^l*2^(min f (h+e)) := by
  have s : 2^h ≤ 2^(k+1) := (Nat.pow_le_pow_left (by decide : 2 ≤ 3) h).trans
    ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans near)
  have high := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp s
  have u := Nat.pow_le_pow_right (by decide : 0 < 2) (show h+f ≤ k+1+min f (h+e) by omega)
  rw [pow_add,pow_add 2 (k+1)] at u
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(k+1))
  calc
    _ = (2^(k+1)*(2^e*v))*(2^h*Z) := by ring
    _ ≤ 3^l*(2^h*Z) := Nat.mul_le_mul_right _ r.size
    _ < 3^l*(2^h*2^f) := Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left den (Nat.two_pow_pos _)) (by positivity)
    _ ≤ _ := by rw [mul_left_comm (2^(k+1))]; exact Nat.mul_le_mul_left _ u

theorem Root.separate (r : Root n k l e v W) (t : Root n k (l+h) f u Z)
    (cut : f ≤ k) (near : 3^h*2^(e-f) ≤ 2^(k+1)) :
    h=0 ∧ 2^f*u*W=2^e*v*Z := by
  apply r.phase.align t.phase _ _ (t.small r.den near) (r.short t.den cut near)
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (pow_dvd_pow 2 (min_le_left _ _)) _) _
  rw [← mul_assoc,← pow_add]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (pow_dvd_pow 2 (min_le_right _ _)) _) _

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts
