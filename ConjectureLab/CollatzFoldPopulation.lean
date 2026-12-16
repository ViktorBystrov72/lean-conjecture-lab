module

public import ConjectureLab.CollatzFoldShort
public import ConjectureLab.CollatzFoldCeiling
import Mathlib.Tactic.Linarith

/-!
# A population bound at 36.5 times the floor

Use 45 inputs, 18 ordered pairs and 53 labels. Exactly eight pivots
need an additional label. Ceilings are expressed in half units of the
floor so that the last one is the integer 73 times 2^70.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

open Finset FoldCode Periods

variable {x m : ℕ}

theorem FoldCode.short_eleven : tagTotal 45 18 53 11 = 68424201457 := by
  have v (j : ℕ) : 18+j-1 = 17+j := by omega
  unfold tagTotal pairCapacity
  simp_rw [v,Nat.add_choose]
  decide +kernel

theorem High.short_paired_bound (h : High (2^71) x 355504839929)
    (e : orbit step 355504839929 x = x) (pos : 0 < m) (z : m ≤ 90) :
    (137528045312-665)*(142948/100000:ℝ) +
        (112/100)*(11*(137528045312-44)-68424201457)/45 ≤
      (m:ℝ)/2*6365666469 + (2+11*112/100)*(largeOdds (m*2^70) x 355504839929).card := by
  have s : m*2^70 ≤ 140*3^44 := (Nat.mul_le_mul_right _ z).trans (by decide)
  obtain ⟨Y,T,r,b,v,g,c⟩ := h.odd_lap (by decide) (h.long_counts e) (by decide) e (h.simple_lap e)
  have a := r.tagged_estimate b (Nat.mul_pos pos (by decide : 0 < 2^70))
    (by decide : 0 < 45) (by decide) (shortLabels s) (p:=18) (by decide) v
    calibrated_weight (by norm_num) 11
  rw [← g,short_eleven,show 137528045312+1-45 = (137528045268:ℕ) by decide] at a
  have j : ((exceed (m*2^70) Y 137528045312).card:ℝ) ≤
      (largeOdds (m*2^70) x 355504839929).card := Nat.cast_le.mpr (c _)
  have t := (cost_box (t:=217976794617) (d:=137528045312) (i:=2) (j:=1) rfl rfl).2
  simp only [Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow,Nat.cast_one] at a t
  have u : 3*((m:ℝ)*2^70)*gap 217976794617 137528045312 ≤ m/2*6365666469 := by
    rw [show (2:ℝ)^71 = 2^70*2 from pow_succ _ _] at t
    linarith only [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) m)]
  have f := a.trans (add_le_add
    (mul_le_mul_of_nonneg_left u (by norm_num))
    (mul_le_mul_of_nonneg_left j (by norm_num)))
  linarith only [f]

theorem High.short_paired_count {R : ℕ} (h : High (2^71) x 355504839929)
    (e : orbit step 355504839929 x = x) (pos : 0 < m) (z : m ≤ 90)
    (q : (m:ℝ)/2*6365666469 + (2+11*112/100)*(R:ℝ) <
      (137528045312-665)*(142948/100000:ℝ) +
        (112/100)*(11*(137528045312-44)-68424201457)/45) :
    R+1 ≤ (largeOdds (m*2^70) x 355504839929).card := by
  have a := q.trans_le (h.short_paired_bound e pos z)
  by_contra! s
  have b : ((largeOdds (m*2^70) x 355504839929).card:ℝ) ≤ R :=
    Nat.cast_le.mpr (Nat.le_of_lt_succ s)
  exact a.not_ge (add_le_add le_rfl (mul_le_mul_of_nonneg_left b (by norm_num)))

/-- At the previous ceiling, shortening the word improves the count. -/
theorem High.short_paired_at_36 (h : High (2^71) x 355504839929)
    (e : orbit step 355504839929 x = x) :
    235943900 ≤ (largeOdds (36*2^71) x 355504839929).card := by
  rw [show 36*2^71 = (72*2^70:ℕ) by decide]
  exact h.short_paired_count (m:=72) (R:=235943899) e (by decide) (by decide) (by norm_num)

/-- This many distinct odd inputs must strictly exceed 36.5 times the floor. -/
theorem High.short_paired_population (h : High (2^71) x 355504839929)
    (e : orbit step 355504839929 x = x) :
    13679010 ≤ (largeOdds (73*2^70) x 355504839929).card :=
  h.short_paired_count (m:=73) (R:=13679009) e (by decide) (by decide) (by norm_num)

end ConjectureLab.Collatz.Returns
