module

public import ConjectureLab.CollatzSparseValleyCharge
public import ConjectureLab.CollatzCurveGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A Farey interval for all positive gaps below a period bound

For a/q < log_3(2) < b/r and qb-ra=1, no fraction with denominator
strictly below q+r lies between a/q and b/r. The lower endpoint also
minimizes the positive linear form. A positive gap off its ray exceeds
1/q. All tests for the endpoints use integer powers.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

open LogTwoThree

section

structure Farey where
  q : ℕ
  a : ℕ
  r : ℕ
  b : ℕ

namespace Farey

variable {F : Farey} {s p u k z : ℕ}

structure Valid (F : Farey) : Prop where
  left : 3^F.a < 2^F.q
  right : 2^F.r < 3^F.b
  det : F.q*F.b = F.r*F.a+1
  pos : 0 < F.r
  small : F.b ≤ F.r

theorem Valid.qpos (e : F.Valid) : 0 < F.q :=
  lt_of_le_of_lt (Nat.zero_le _) (Markers.binary_longer e.left)

theorem Valid.gaps (e : F.Valid) : 0 < diff F.q F.a ∧ diff F.r F.b < 0 := by
  have l := Real.log_lt_log (by positivity) (show (3:ℝ)^F.a < 2^F.q by exact_mod_cast e.left)
  have r := Real.log_lt_log (by positivity) (show (2:ℝ)^F.r < 3^F.b by exact_mod_cast e.right)
  rw [Real.log_pow,Real.log_pow] at l r
  exact ⟨sub_pos.mpr l,sub_neg.mpr r⟩

theorem Valid.above (e : F.Valid) (ps : 0 < s) (g : 3^u < 2^s) :
    u*F.r < s*F.b := by
  have h := Nat.pow_lt_pow_left g e.pos.ne'
  have t := Nat.pow_lt_pow_left e.right ps.ne'
  rw [← pow_mul,← pow_mul] at h t
  rw [mul_comm s F.r] at h
  rw [mul_comm s F.b]
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<3)).mp (h.trans t)

theorem Valid.below (e : F.Valid) (ps : 0 < s) (short : s < F.q+F.r)
    (g : 3^u < 2^s) : u*F.q ≤ s*F.a := by
  have one := Nat.mul_le_mul_left F.q (Nat.succ_le_of_lt (e.above ps g))
  by_contra! lt
  have two := Nat.mul_le_mul_left F.r (Nat.succ_le_of_lt lt)
  have t := congrArg (fun m => s*m) e.det
  linarith only [short,t,one,two]

theorem Valid.up (e : F.Valid) (ps : 0 < s) (short : s < F.q+F.r)
    (more : s*F.a < u*F.q) : 2^s < 3^u := by
  rcases lt_or_gt_of_ne (Markers.powers_ne ps u) with h|h
  · exact False.elim (more.not_ge (e.below ps short h))
  exact h

theorem Valid.best (e : F.Valid) (ps : 0 < s) (short : s < F.q+F.r)
    (g : 3^u < 2^s) : diff F.q F.a ≤ diff s u := by
  have h : (u:ℝ)*F.r+1 ≤ s*F.b := by exact_mod_cast Nat.succ_le_of_lt (e.above ps g)
  have v : (u:ℝ)*F.q ≤ s*F.a := by exact_mod_cast e.below ps short g
  have d : (F.q:ℝ)*F.b = F.r*F.a+1 := by exact_mod_cast e.det
  have l := mul_le_mul_of_nonneg_right h e.gaps.1.le
  have r := mul_le_mul_of_nonneg_right v (neg_nonneg.mpr e.gaps.2.le)
  have a := congrArg (fun j => j*diff s u) d
  unfold diff at l r a ⊢
  linarith only [l,r,a]

theorem Valid.off_ray (e : F.Valid) (extra : u*F.q < s*F.a) :
    1 < (F.q:ℝ)*diff s u := by
  have a : (u:ℝ)*F.q+1 ≤ s*F.a := by exact_mod_cast Nat.succ_le_of_lt extra
  have b := mul_le_mul_of_nonneg_right a (show 0 ≤ Real.log 3 by
    linarith only [CurveBounds.log_three])
  have c := mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) e.gaps.1.le
  unfold diff at c ⊢
  linarith only [b,c,CurveBounds.log_three]

theorem gap_lower (F : Farey) :
    ((2:ℝ)^F.q - 3^F.a) ≤ diff F.q F.a * 2^F.q := by
  have h := mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 3^F.a/2^F.q))
    (by positivity : (0:ℝ) ≤ 2^F.q)
  rw [sub_mul,div_mul_cancel₀ _ (by positivity),one_mul,
    Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow] at h
  unfold diff
  linarith only [h]

def cutoff (F : Farey) (k : ℕ) : ℕ := k*2^F.q/(2^F.q-3^F.a)+1

end Farey

variable {F : Farey} {z p k : ℕ}

theorem Minimum.powers (e : Minimum z p) : 3^oddSteps p z < 2^p := by
  have a : 3^oddSteps p z*z ≤ 2^p*z := by
    simpa only [e.loop] using (show 3^oddSteps p z*z ≤ 2^p*orbit shortcut p z by
      rw [evaluate]
      exact Nat.le_add_right _ _)
  exact lt_of_le_of_ne (Nat.le_of_mul_le_mul_right a e.pos) (Markers.powers_ne e.long _)

theorem Minimum.farey (e : Minimum z p) (few : ABC.valleys p z ≤ k)
    (ok : F.Valid) (short : p < F.q+F.r) : z < F.cutoff k := by
  have h := e.log_charge few
  rw [abs_of_pos e.positive_diff] at h
  have a := (mul_le_mul_of_nonneg_left (ok.best e.long short e.powers)
    (Nat.cast_nonneg (α:=ℝ) z)).trans h
  have r : (z:ℝ)*(2^F.q-3^F.a) ≤ k*2^F.q := by
    apply (mul_le_mul_of_nonneg_left F.gap_lower (Nat.cast_nonneg _)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right a (by positivity)
  apply Nat.lt_succ_of_le
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt ok.left)).mpr
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_sub ok.left.le]
  push_cast
  exact r

theorem Minimum.ray (e : Minimum z p) (few : ABC.valleys p z ≤ k)
    (ok : F.Valid) (short : p < F.q+F.r) (high : k*F.q ≤ z) :
    oddSteps p z*F.q=p*F.a := by
  have le := ok.below e.long short e.powers
  apply le.antisymm
  by_contra! lt
  have t := ok.off_ray lt
  have h := e.log_charge few
  rw [abs_of_pos e.positive_diff] at h
  have c := (mul_le_mul_of_nonneg_right
    (by exact_mod_cast high : (k:ℝ)*F.q ≤ z) e.positive_diff.le).trans h
  have pk : 0 < k := by
    have zz := e.pos
    exact_mod_cast (mul_pos (by positivity : (0:ℝ) < z) e.positive_diff).trans_le h
  linarith only [c,mul_lt_mul_of_pos_left t (by positivity : (0:ℝ)<k)]

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
