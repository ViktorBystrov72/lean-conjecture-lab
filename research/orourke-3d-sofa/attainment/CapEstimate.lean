import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Two quantitative steps in the stationary slab argument

The first lemma isolates the loss in a monotone truncated cutoff.
The second is a finite induction proof of extinction under a shrinking
level estimate. F represents the fourth root of the local integral.
-/

open Set
namespace OrourkeSofa.Cap

/-- If the vertical increment has the unfavorable sign after truncation,
the vertical change and the cutoff change are both bounded by the
horizontal error. -/
lemma cutoff (y₀ y₁ a₀ a₁ s : ℝ)
    (bad : 0 < (y₁-y₀) * (min 0 (y₀+a₀-s) - min 0 (y₁+a₁-s))) :
    |y₁-y₀| ≤ |a₁-a₀| ∧
    |min 0 (y₀+a₀-s) - min 0 (y₁+a₁-s)| ≤ |a₁-a₀| := by
  rcases (mul_pos_iff.mp bad) with ⟨p,q⟩|⟨p,q⟩
  · have lt := sub_pos.mp q
    have h := min_le_right 0 (y₀+a₀-s)
    have e : min 0 (y₁+a₁-s) = y₁+a₁-s := min_eq_right (by
      by_contra! n
      rw [min_eq_left n.le] at lt
      exact (min_le_left _ _).not_gt lt)
    rw [abs_of_pos p,abs_of_pos q]
    have lo := neg_le_abs (a₁-a₀)
    constructor <;> linarith
  · have lt := sub_neg.mp q
    have h := min_le_right 0 (y₁+a₁-s)
    have e : min 0 (y₀+a₀-s) = y₀+a₀-s := min_eq_right (by
      by_contra! n
      rw [min_eq_left n.le] at lt
      exact (min_le_left _ _).not_gt lt)
    rw [abs_of_neg p,abs_of_neg q]
    have lo := le_abs_self (a₁-a₀)
    constructor <;> linarith

lemma positive_bound (x₀ x₁ y₀ y₁ s B L : ℝ)
    (h : |B * (x₁+x₀) * (x₁-x₀)| ≤ L)
    (bad : 0 < (y₁-y₀) *
      (min 0 (y₀+B*x₀^2-s) - min 0 (y₁+B*x₁^2-s))) :
    (y₁-y₀) * (min 0 (y₀+B*x₀^2-s) - min 0 (y₁+B*x₁^2-s)) ≤ L^2 := by
  obtain ⟨a,b⟩ := cutoff y₀ y₁ (B*x₀^2) (B*x₁^2) s bad
  rw [show B * (x₁+x₀) * (x₁-x₀) = B*x₁^2 - B*x₀^2 by ring] at h
  rw [← abs_of_pos bad,abs_mul,sq L]
  exact mul_le_mul (a.trans h) (b.trans h) (abs_nonneg _) ((abs_nonneg _).trans h)

/-- An adaptive fourth-root step cannot omit a positive contribution
which would put a disk of radius proportional to the step inside the cap. -/
lemma no_escape (H δ A R c : ℝ) (pos : 0 < H) (rpos : 0 < R)
    (large : 1 < c*A^4) (size : δ^4 = A^4 * R^2 * H)
    (disk : c*δ^2*(δ/R)^2 ≤ H) : False := by
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos rpos)] at disk
  have a : H * R^2 < c * (A^4 * R^2 * H) := by
    nlinarith only [mul_lt_mul_of_pos_right large (mul_pos pos (sq_pos_of_pos rpos))]
  rw [← size] at a
  nlinarith only [a,disk]

/-- A monotone nonnegative profile must vanish at a positive scale
if each step loses at most D times its current value in radius and
at least half its current value in height. -/
theorem extinction (F : ℝ → ℝ) (t D : ℝ) (ht : 0 < t) (hd : 0 ≤ D)
    (mono : MonotoneOn F (Icc (t/2) t))
    (nn : ∀ x ∈ Icc (t/2) t, 0 ≤ F x)
    (small : 2*D*F t ≤ t/2)
    (step : ∀ x ∈ Icc (t/2) t, ∃ y ≤ x, x-y ≤ D*F x ∧ F y ≤ F x / 2) :
    F (t/2) = 0 := by
  have seq (n : ℕ) :
      ∃ x ∈ Icc (t/2) t, t/2 + 2*D*F x ≤ x ∧ F x ≤ (1/2:ℝ)^n * F t := by
    induction n with
    | zero => exact ⟨t,⟨by linarith,le_rfl⟩,by linarith,by simp⟩
    | succ n ih =>
      obtain ⟨x,hx,inv,bnd⟩ := ih
      obtain ⟨y,le,diff,half⟩ := step x hx
      have nd := mul_nonneg hd (nn x hx)
      refine ⟨y,⟨by linarith,le.trans hx.2⟩,?_,?_⟩
      · nlinarith only [inv,diff,mul_le_mul_of_nonneg_left half hd]
      · rw [pow_succ]
        linarith
  have low : t/2 ∈ Icc (t/2) t := ⟨le_rfl,by linarith⟩
  have all (n : ℕ) : F (t/2) ≤ (1/2:ℝ)^n * F t := by
    obtain ⟨x,hx,_,bnd⟩ := seq n
    exact (mono low hx hx.1).trans bnd
  have tend := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)).mul_const (F t)
  rw [zero_mul] at tend
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds tend all) (nn _ low)

#print axioms positive_bound
#print axioms no_escape
#print axioms extinction

end OrourkeSofa.Cap
