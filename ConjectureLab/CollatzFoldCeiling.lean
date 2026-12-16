module

public import ConjectureLab.CollatzFoldWindows
public import ConjectureLab.CollatzHeightCeiling
import Mathlib.Tactic.Linarith

/-!
# A population bound at 36 times the floor

Combine the ordered pairs with the calibrated level weight. The window
estimate applies to arbitrary distinct segments of a high odd run.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

open Finset FoldCode Periods

variable {M n p d x : ℕ} {Y T : ℕ → ℕ}

theorem Run.tagged_estimate {A B C : ℝ} {L : ℕ}
    (r : Run Y T) (h : ∀ k, 2^71 ≤ orbit step k (Y 0))
    (m : 0 < M) (pos : 0 < n) (l : n ≤ 665) (labels : Labels M n L)
    (a : 665*p ≤ 276*(n-1)) (unique : Set.InjOn Y (range d))
    (w : TierWeight A B C) (q : C ≤ 199/100) (u : ℕ) :
    n*((d:ℝ)-665)*A + C*(u*(↑(d+1-n : ℕ):ℝ) - tagTotal n p L u) ≤
      n*(3*M*(∑ i ∈ range d, charge (Y i))) + n*(B+C*u)*(exceed M Y d).card := by
  have f := r.tagged_windows h pos l labels a unique u
  have b : (u:ℝ)*↑(d+1-n : ℕ) ≤ tagTotal n p L u + n*(tierSum M Y d:ℝ) +
      u*n*(exceed M Y d).card := by exact_mod_cast f
  have t := r.tier_estimate h m w q d
  linarith only [mul_le_mul_of_nonneg_left b w.2.2.1,
    mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) n)]

theorem Run.paired_estimate {A B C : ℝ}
    (r : Run Y T) (h : ∀ k, 2^71 ≤ orbit step k (Y 0))
    (m : 0 < M) (pos : 0 < n) (l : n ≤ 665) (z : M ≤ 4*3^(n-1))
    (a : 665*p ≤ 276*(n-1)) (unique : Set.InjOn Y (range d))
    (w : TierWeight A B C) (q : C ≤ 199/100) (u : ℕ) :
    n*((d:ℝ)-665)*A + C*(u*(↑(d+1-n : ℕ):ℝ) - pairTotal n p u) ≤
      n*(3*M*(∑ i ∈ range d, charge (Y i))) + n*(B+C*u)*(exceed M Y d).card :=
  r.tagged_estimate h m pos l (basicLabels z) a unique w q u

theorem FoldCode.pair_eleven : pairTotal 48 19 11 = 106187967600 := by
  have v (j : ℕ) : 19+j-1 = 18+j := by omega
  unfold pairTotal pairCapacity
  simp_rw [v,Nat.add_choose]
  decide +kernel

theorem High.paired_ceiling_bound {m : ℕ} (h : High (2^71) x 355504839929)
    (e : orbit step 355504839929 x = x) (pos : 0 < m) (z : m ≤ 45) :
    (137528045312-665)*(142948/100000:ℝ) +
        (112/100)*(11*(137528045312-47)-106187967600)/48 ≤
      (m:ℝ)*6365666469 + (2+11*112/100)*(largeOdds (m*2^71) x 355504839929).card := by
  have s : m*2^71 ≤ 4*3^47 := (Nat.mul_le_mul_right _ z).trans (by decide)
  obtain ⟨Y,T,r,b,v,g,c⟩ := h.odd_lap (by decide) (h.long_counts e) (by decide) e (h.simple_lap e)
  have a := r.paired_estimate b (Nat.mul_pos pos (by decide : 0 < 2^71))
    (by decide : 0 < 48) (by decide) s (p:=19) (by decide) v
    calibrated_weight (by norm_num) 11
  rw [← g,pair_eleven,show 137528045312+1-48 = (137528045265:ℕ) by decide] at a
  have j : ((exceed (m*2^71) Y 137528045312).card:ℝ) ≤
      (largeOdds (m*2^71) x 355504839929).card := Nat.cast_le.mpr (c _)
  have t := (cost_box (t:=217976794617) (d:=137528045312) (i:=2) (j:=1) rfl rfl).2
  simp only [Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow,Nat.cast_one] at a t
  have u : 3*((m:ℝ)*2^71)*gap 217976794617 137528045312 ≤ m*6365666469 := by
    linarith only [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) m)]
  have f := a.trans (add_le_add
    (mul_le_mul_of_nonneg_left u (by norm_num))
    (mul_le_mul_of_nonneg_left j (by norm_num)))
  linarith only [f]

theorem High.paired_count {m R : ℕ} (h : High (2^71) x 355504839929)
    (e : orbit step 355504839929 x = x) (pos : 0 < m) (z : m ≤ 45)
    (q : (m:ℝ)*6365666469 + (2+11*112/100)*(R:ℝ) <
      (137528045312-665)*(142948/100000:ℝ) +
        (112/100)*(11*(137528045312-47)-106187967600)/48) :
    R+1 ≤ (largeOdds (m*2^71) x 355504839929).card := by
  have a := q.trans_le (h.paired_ceiling_bound e pos z)
  by_contra! s
  have b : ((largeOdds (m*2^71) x 355504839929).card:ℝ) ≤ R :=
    Nat.cast_le.mpr (Nat.le_of_lt_succ s)
  exact a.not_ge (add_le_add le_rfl (mul_le_mul_of_nonneg_left b (by norm_num)))

/-- A high return of this ordinary length requires at least 17,509,923
distinct odd integers strictly above 36 times the floor. -/
theorem High.paired_population (h : High (2^71) x 355504839929)
    (e : orbit step 355504839929 x = x) :
    17509923 ≤ (largeOdds (36*2^71) x 355504839929).card :=
  h.paired_count (m:=36) (R:=17509922) e (by decide) (by decide) (by norm_num)

/-- At lower ceilings the same budget also yields larger populations. -/
theorem High.paired_profile (h : High (2^71) x 355504839929)
    (e : orbit step 355504839929 x = x) :
    1351099267 ≤ (largeOdds (33*2^71) x 355504839929).card ∧
    906569485 ≤ (largeOdds (34*2^71) x 355504839929).card ∧
    462039704 ≤ (largeOdds (35*2^71) x 355504839929).card ∧
    17509923 ≤ (largeOdds (36*2^71) x 355504839929).card :=
  ⟨h.paired_count (m:=33) (R:=1351099266) e (by decide) (by decide) (by norm_num),
   h.paired_count (m:=34) (R:=906569484) e (by decide) (by decide) (by norm_num),
   h.paired_count (m:=35) (R:=462039703) e (by decide) (by decide) (by norm_num),
   h.paired_population e⟩

end ConjectureLab.Collatz.Returns
