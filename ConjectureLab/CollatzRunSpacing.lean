module

public import ConjectureLab.CollatzTailWidth
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Separation between two low-digit paths from the same source

The affine normalization of 2x + 1 increases strictly at *every* step.
Its increments control the cubic error in replacing a cut endpoint by
a power of three. Two close times from the same source therefore force
a definite increase in that normalization.
-/

@[expose] public section
namespace ConjectureLab.Collatz

/-- Reciprocal of the slope along a path. -/
noncomputable def inverseSlope (p u : ℕ) : ℝ := 2 ^ p / 3 ^ oddSteps p u

/-- Unlike the normalization of x or x+1, this one has a strictly
positive increment at either parity. -/
noncomputable def centered (p u : ℕ) : ℝ :=
  inverseSlope p u * (2 * (orbit shortcut p u : ℝ) + 1)

/-- Replace the end of the low path, R, by the nearby power 3^h. -/
noncomputable def cutRatio (v p : ℕ) : ℝ := 2 ^ p / 3 ^ v

theorem inverseSlope_pos (p u : ℕ) : 0 < inverseSlope p u := by
  unfold inverseSlope
  positivity

theorem centered_pos (p u : ℕ) : 0 < centered p u := by
  unfold centered inverseSlope
  positivity

theorem centered_step (p u : ℕ) :
    centered (p+1) u = centered p u + inverseSlope (p+1) u / 2 := by
  let x := orbit shortcut p u
  have local_eq :
      2 * (2 * (shortcut x : ℝ) + 1) =
        3 ^ oddSteps 1 x * (2 * (x : ℝ) + 1) + 1 := by
    by_cases even : x % 2 = 0
    · have eq : 2 * (shortcut x : ℝ) = x := by
        exact_mod_cast (show 2 * shortcut x = x by simp [shortcut, even]; omega)
      simp [oddSteps, even, eq]
      ring
    · have eq : 2 * (shortcut x : ℝ) = 3 * (x : ℝ) + 1 := by
        exact_mod_cast (show 2 * shortcut x = 3 * x + 1 by simp [shortcut, even]; omega)
      simp [oddSteps, even, eq]
      ring
  unfold centered inverseSlope
  rw [shortcut_orbit_add p, oddSteps_add p, pow_add (3 : ℝ), pow_succ (2 : ℝ)]
  change _ * (2 * (shortcut x : ℝ) + 1) = _
  dsimp only [x] at local_eq ⊢
  field_simp
  linear_combination local_eq

theorem centered_mono {p q : ℕ} (le : p ≤ q) (u : ℕ) :
    centered p u ≤ centered q u := by
  induction le with
  | refl => exact le_rfl
  | @step i _ ih =>
    rw [centered_step]
    linarith [inverseSlope_pos (i+1) u]

theorem centered_endpoints {p q : ℕ} (lt : p < q) (u : ℕ) :
    inverseSlope p u ≤ 3 * (centered q u - centered p u) ∧
    inverseSlope q u ≤ 2 * (centered q u - centered p u) := by
  have step : 2 * inverseSlope p u ≤ 3 * inverseSlope (p+1) u := by
    have le : (3 : ℝ) ^ oddSteps 1 (orbit shortcut p u) ≤ 3 := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
        (oddSteps_le 1 (orbit shortcut p u))
    unfold inverseSlope
    rw [oddSteps_add p, pow_add (3 : ℝ), pow_succ (2 : ℝ)]
    field_simp
    linarith
  have first := centered_mono lt u
  rw [centered_step] at first
  cases q with
  | zero => omega
  | succ q =>
    have last := centered_step q u
    have le := centered_mono (by omega : p ≤ q) u
    constructor <;> linarith


theorem RunCut.ratio_gt_one {v p u : ℕ} (cut : RunCut v p u) : 1 < cutRatio v p := by
  unfold cutRatio
  rw [one_lt_div (by positivity)]
  have h := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos u)) cut.short
  exact_mod_cast h

theorem RunCut.centered_error {v p u B : ℕ} (cut : RunCut v p u)
    (cap : cutRatio v p ≤ B) :
    centered p u < 2 * cutRatio v p ∧
    (2 * cutRatio v p - centered p u) ^ 3 ≤ 8 * (B : ℝ) ^ 2 * inverseSlope p u := by
  obtain ⟨h, count, low, high⟩ := cut
  let y := orbit shortcut p u
  let S := inverseSlope p u
  have pos : 0 < S := inverseSlope_pos _ _
  have scale : cutRatio v p = S * 3 ^ h := by
    dsimp only [S, cutRatio, inverseSlope]
    rw [count, pow_add]
    field_simp
  have lo : (y : ℝ) + 1 < 3 ^ h := by exact_mod_cast low
  have hi : (3 : ℝ) ^ h ≤ (y : ℝ) + 2 ^ h := by exact_mod_cast high
  change S * (2 * (y : ℝ) + 1) < _ ∧
    (_ - S * (2 * (y : ℝ) + 1)) ^ 3 ≤ _ * S
  rw [scale] at cap ⊢
  have above : S * (2 * (y : ℝ) + 1) < 2 * (S * 3 ^ h) := by
    rw [mul_left_comm]
    exact mul_lt_mul_of_pos_left (by linarith) pos
  refine ⟨above, ?_⟩
  have diff : 2 * (S * 3 ^ h) - S * (2 * (y : ℝ) + 1) ≤ 2 * S * 2 ^ h := by
    rw [mul_left_comm, ← mul_sub, mul_comm 2 S, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) pos.le
  have powers : ((2 : ℝ) ^ h) ^ 3 ≤ ((3 : ℝ) ^ h) ^ 2 := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm h, Nat.mul_comm h 2, pow_mul, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc
    _ ≤ (2 * S * 2 ^ h) ^ 3 := pow_le_pow_left₀ (sub_nonneg.mpr above.le) diff _
    _ = (2 * S) ^ 3 * (2 ^ h) ^ 3 := mul_pow _ _ _
    _ ≤ (2 * S) ^ 3 * (3 ^ h) ^ 2 := mul_le_mul_of_nonneg_left powers (by positivity)
    _ = 8 * (S * 3 ^ h) ^ 2 * S := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) cap _) (by norm_num)) pos.le


private theorem ratio_gap {p q v w D : ℕ} (lt : p < q) (near : q ≤ p + D)
    (one : 1 < cutRatio v p) (two : 1 < cutRatio w q) :
    1 ≤ (2 : ℝ) ^ D * (cutRatio v p - cutRatio w q) ∨
    1 ≤ (2 : ℝ) ^ D * (cutRatio w q - cutRatio v p) := by
  let r := q - p
  have long : 0 < r := by dsimp [r]; omega
  have ge : (2 : ℝ) ≤ 2 ^ r := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) long
  have bound : (2 : ℝ) ^ r ≤ 2 ^ D :=
    pow_le_pow_right₀ (by norm_num) (by dsimp [r]; omega)
  have eq : (2 : ℝ) ^ r * cutRatio v p = cutRatio v q := by
    unfold cutRatio
    rw [← mul_div_assoc, ← pow_add, show r + p = q by dsimp [r]; omega]
  by_cases order : v ≤ w
  · let d := w - v
    have ratio : (2 : ℝ) ^ r * cutRatio v p = 3 ^ d * cutRatio w q := by
      rw [eq]
      unfold cutRatio
      rw [show w = v + d by dsimp [d]; omega, pow_add]
      field_simp
    have odd : 3 ^ d % 2 = 1 := by rw [Nat.pow_mod]; simp
    have even : 2 ∣ 2 ^ r := Nat.pow_dvd_pow 2 (show 1 ≤ r from long)
    rcases lt_or_gt_of_ne (show (3 : ℕ) ^ d ≠ 2 ^ r by omega) with low | high
    · right
      have diff : (3 : ℝ) ^ d + 1 ≤ 2 ^ r := by exact_mod_cast low
      have part : 1 ≤ (2 : ℝ) ^ r * (cutRatio w q - cutRatio v p) := by
        linarith [mul_le_mul_of_nonneg_right diff (by linarith : 0 ≤ cutRatio w q)]
      apply le_trans part
      apply mul_le_mul_of_nonneg_right bound
      exact nonneg_of_mul_nonneg_right (le_trans zero_le_one part) (by positivity)
    · left
      have diff : (2 : ℝ) ^ r + 1 ≤ 3 ^ d := by exact_mod_cast high
      have part : 1 ≤ (2 : ℝ) ^ r * (cutRatio v p - cutRatio w q) := by
        linarith [mul_le_mul_of_nonneg_right diff (by linarith : 0 ≤ cutRatio w q)]
      apply le_trans part
      apply mul_le_mul_of_nonneg_right bound
      exact nonneg_of_mul_nonneg_right (le_trans zero_le_one part) (by positivity)
  · right
    have hi : cutRatio v q ≤ cutRatio w q := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have gap : 1 ≤ cutRatio w q - cutRatio v p := by
      linarith [mul_le_mul_of_nonneg_right ge (by linarith : 0 ≤ cutRatio v p)]
    exact one_le_mul_of_one_le_of_one_le (by linarith) gap


/-- Distinct close times admitting a cut from the same source have
separated centered values, regardless of the ternary exponents v,w. -/
theorem RunCut.spacing {u p q v w B D : ℕ}
    (left : RunCut v p u) (right : RunCut w q u)
    (lo : cutRatio v p ≤ B) (hi : cutRatio w q ≤ B)
    (lt : p < q) (near : q ≤ p + D) :
    1 ≤ 24 * (B : ℝ) ^ 2 * 8 ^ D * (centered q u - centered p u) := by
  let K : ℝ := 2 ^ D
  let Δ := centered q u - centered p u
  have one : (1 : ℝ) ≤ B := le_trans left.ratio_gt_one.le lo
  have kpos : 0 < K := by dsimp only [K]; positivity
  have ge : 1 ≤ K := one_le_pow₀ (by norm_num)
  have cube : K ^ 3 = 8 ^ D := by
    dsimp only [K]
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have first := left.centered_error lo
  have last := right.centered_error hi
  obtain ⟨l, r⟩ := centered_endpoints lt u
  have dpos : 0 ≤ Δ := sub_nonneg.mpr (centered_mono lt.le u)
  have via (e S : ℝ) (excess : 1 ≤ K * e) (small : e ^ 3 ≤ 8 * (B : ℝ) ^ 2 * S)
      (bound : S ≤ 3 * Δ) :
      1 ≤ 24 * (B : ℝ) ^ 2 * 8 ^ D * Δ := by
    calc
      _ ≤ (K * e) ^ 3 := one_le_pow₀ excess
      _ = 8 ^ D * e ^ 3 := by rw [mul_pow, cube]
      _ ≤ 8 ^ D * (8 * (B : ℝ) ^ 2 * (3 * Δ)) :=
        mul_le_mul_of_nonneg_left (le_trans small (mul_le_mul_of_nonneg_left bound
          (by positivity))) (by positivity)
      _ = _ := by ring
  have force := ratio_gap lt near left.ratio_gt_one right.ratio_gt_one
  change 1 ≤ K * (cutRatio v p - cutRatio w q) ∨
    1 ≤ K * (cutRatio w q - cutRatio v p) at force
  rcases force with low | high
  · apply via _ _ _ first.2 l
    have a := mul_lt_mul_of_pos_left last.1 kpos
    have b := mul_le_mul_of_nonneg_left (centered_mono lt.le u) kpos.le
    linarith
  · by_cases far : 1 ≤ K * Δ
    · have scale : K ≤ 24 * (B : ℝ) ^ 2 * 8 ^ D := by
        rw [← cube]
        have gb : 1 ≤ (B : ℝ) ^ 2 := one_le_pow₀ one
        calc
          K ≤ K ^ 3 := by simpa using pow_le_pow_right₀ ge (show 1 ≤ 3 by decide)
          _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith)
      exact le_trans far (mul_le_mul_of_nonneg_right scale dpos)
    · refine via _ _ ?_ last.2 ?_
      · have a := mul_lt_mul_of_pos_left first.1 kpos
        dsimp only [Δ] at far
        linarith
      · change inverseSlope q u ≤ 2 * Δ at r
        linarith

end ConjectureLab.Collatz
