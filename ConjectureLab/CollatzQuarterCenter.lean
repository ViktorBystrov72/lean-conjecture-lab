module

public import ConjectureLab.CollatzSparseCrossing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# A common center for a family of affine Collatz forecasts

With this shift the normalized coordinate increases by the inverse
multiplier on both branches. A single real parameter works on all chosen
dates exactly when their weighted interval inequalities hold.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Quarter

open Partners ConjectureLab.Collatz.Balanced Finset

noncomputable section

variable {x i j b : ℕ} {H C : ℝ} {s : Finset ℕ}

/-- Reciprocal of the multiplier at date i. -/
def weight (x i : ℕ) : ℝ := 2^i / (3:ℝ)^oddSteps i x

/-- Normalized, strictly increasing coordinate. -/
def level (x i : ℕ) : ℝ :=
  (4 * (orbit shortcut i x : ℝ) + 1) * weight x i

def Fits (x i : ℕ) (H C : ℝ) : Prop := |level x i - C| ≤ H * weight x i

theorem weight_pos (x i : ℕ) : 0 < weight x i := by
  unfold weight
  positivity

theorem step (x i : ℕ) :
    level x (i+1) = level x i + weight x i ∧
    (weight x (i+1) = 2 * weight x i ∨ 3 * weight x (i+1) = 2 * weight x i) := by
  by_cases e : orbit shortcut i x % 2 = 0
  · have k : weight x (i+1) = 2 * weight x i := by
      rw [weight,weight,(Sparse.next_even e).1,pow_succ]
      ring
    have z : 2 * orbit shortcut (i+1) x = orbit shortcut i x := by
      rw [shortcut_orbit_add]
      change 2 * shortcut (orbit shortcut i x) = _
      rw [shortcut,ite_eq_left e]
      omega
    have v : 2 * (orbit shortcut (i+1) x : ℝ) = orbit shortcut i x := by
      exact_mod_cast z
    refine ⟨?_,Or.inl k⟩
    rw [level,level,k,← v]
    ring
  · have k : 3 * weight x (i+1) = 2 * weight x i := by
      rw [weight,weight,(Sparse.next_odd e).1,pow_succ,pow_succ]
      field_simp
    have z : 2 * orbit shortcut (i+1) x = 3 * orbit shortcut i x + 1 := by
      rw [shortcut_orbit_add]
      change 2 * shortcut (orbit shortcut i x) = _
      rw [shortcut,ite_eq_right e]
      omega
    have v : 2 * (orbit shortcut (i+1) x : ℝ) = 3 * orbit shortcut i x + 1 := by
      exact_mod_cast z
    refine ⟨?_,Or.inr k⟩
    rw [level,level, show (orbit shortcut (i+1) x : ℝ) =
      (3 * (orbit shortcut i x : ℝ) + 1)/2 by linarith only [v],
      show weight x i = 3 * weight x (i+1) / 2 by linarith only [k]]
    ring

theorem increment (x : ℕ) (le : i ≤ j) :
    ∑ k ∈ Ico i j, weight x k = level x j - level x i := by
  rw [← sum_Ico_sub (level x) le]
  exact sum_congr rfl fun k _ => by rw [(step x k).1,add_sub_cancel_left]

theorem increasing (x : ℕ) : StrictMono (level x) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [(step x i).1]
  exact lt_add_of_pos_right _ (weight_pos x i)

theorem fits_iff :
    Fits x i H C ↔
      |(4 * (orbit shortcut i x : ℝ) + 1) * 2^i - C * 3^oddSteps i x| ≤ H * 2^i := by
  rw [Fits,level,weight,← mul_div_assoc,← mul_div_assoc,
    div_sub' (by positivity : (3:ℝ)^oddSteps i x ≠ 0),mul_comm _ C,
    abs_div,abs_of_pos (by positivity : 0 < (3:ℝ)^oddSteps i x)]
  exact div_le_div_iff_of_pos_right (by positivity)

theorem Fits.bound (l : Fits x i H C) (r : Fits x j H C) :
    level x j - level x i ≤ H * (weight x i + weight x j) := by
  rw [Fits,abs_le] at l r
  linarith only [l.1,r.2]

theorem fit_set_iff (h : 0 ≤ H) :
    (∃ C, ∀ i ∈ s, Fits x i H C) ↔
    ∀ i ∈ s, ∀ j ∈ s, i ≤ j →
      ∑ k ∈ Ico i j, weight x k ≤ H * (weight x i + weight x j) := by
  constructor
  · rintro ⟨c,f⟩ i a j b l
    rw [increment x l]
    exact (f i a).bound (f j b)
  intro g
  rcases s.eq_empty_or_nonempty with e|ne
  · exact ⟨0, by simp [e]⟩
  obtain ⟨j,mj,m⟩ := exists_max_image s (fun j => level x j - H * weight x j) ne
  refine ⟨level x j - H * weight x j,fun i mi => ?_⟩
  have t := m i mi
  rw [Fits,abs_le]
  constructor
  · rcases le_total i j with le|le
    · have r := g i mi j mj le
      rw [increment x le] at r
      linarith only [r]
    linarith only [(increasing x).monotone le,mul_nonneg h (weight_pos x i).le,
      mul_nonneg h (weight_pos x j).le]
  linarith only [t]

/-- Anchoring at the largest multiplier loses at most a factor of two. -/
theorem pivot (h : 0 ≤ H) (l : Fits x i H C) (r : Fits x b H C)
    (m : weight x b ≤ weight x i) : Fits x i (2*H) (level x b) := by
  rw [Fits,abs_le]
  constructor <;> linarith only [l.bound r,r.bound l,mul_le_mul_of_nonneg_left m h]

/-- A missed date at a larger radius forces a new record multiplier
if one common center at the smaller radius was possible. -/
theorem missed (h : 0 ≤ H) (l : Fits x i H C) (r : Fits x b H C)
    {Q : ℝ} (f : ¬ Fits x i ((Q+1)*H) (level x b)) :
    Q * weight x i < weight x b := by
  by_contra! g
  apply f
  rw [Fits,abs_le]
  constructor <;> linarith only [l.bound r,r.bound l,mul_le_mul_of_nonneg_left g h]

end
end ConjectureLab.Collatz.Quarter
