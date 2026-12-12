module

public import ConjectureLab.Orourke.RemoteCells

/-!
# One-dimensional closed cells used by both grids

An interval with index i and denominator d has endpoints i/d and
(i+1)/d. Face coordinates have an additional translation by minus one.
-/

@[expose] public section

namespace OrourkeSofa.Remote

open Set

noncomputable section

def leftEnd (d i : ℕ) : ℝ := (i : ℝ) / d
def rightEnd (d i : ℕ) : ℝ := ((i : ℝ) + 1) / d
def middle (d i : ℕ) : ℝ := ((i : ℝ) + 1/2) / d

variable {d m : ℕ}

lemma ends (d i : ℕ) :
    leftEnd d i ≤ middle d i ∧ middle d i ≤ rightEnd d i := by
  unfold leftEnd middle rightEnd
  constructor <;> apply div_le_div_of_nonneg_right _ (by positivity) <;> linarith

lemma end_width (d i : ℕ) : rightEnd d i - leftEnd d i = step d := by
  rw [rightEnd, leftEnd, ← sub_div, add_sub_cancel_left, step]

lemma middle_bound {i : ℕ} {x : ℝ} (hl : leftEnd d i ≤ x) (hr : x ≤ rightEnd d i) :
    |x - middle d i| ≤ step d / 2 := by
  have h : middle d i = leftEnd d i + step d / 2 := by
    unfold middle leftEnd step
    ring
  rw [h,abs_le]
  constructor <;> linarith [end_width d i]

lemma ends_bounded (d : ℕ) (i : Fin m) :
    0 ≤ leftEnd d i ∧ rightEnd d i ≤ (m : ℝ)/d := by
  refine ⟨by unfold leftEnd; positivity,?_⟩
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast i.isLt

lemma ends_cover (hd : 0 < d) (hm : 0 < m) {x : ℝ}
    (hx : 0 ≤ x) (h : x ≤ (m : ℝ) / d) :
    ∃ i : Fin m, leftEnd d i ≤ x ∧ x ≤ rightEnd d i := by
  have hpos : 0 < (d : ℝ) := by exact_mod_cast hd
  have hx' := (le_div_iff₀ hpos).mp h
  have hx₀ := mul_nonneg hx hpos.le
  rcases hx'.lt_or_eq with ht | he
  · refine ⟨⟨⌊x*d⌋₊,(Nat.floor_lt hx₀).mpr ht⟩,
      (div_le_iff₀ hpos).mpr (Nat.floor_le hx₀),
      (le_div_iff₀ hpos).mpr (Nat.lt_floor_add_one _).le⟩
  · have h₁ : ((m-1 : ℕ) : ℝ) + 1 = m := by
      exact_mod_cast Nat.sub_add_cancel hm
    refine ⟨⟨m-1,by omega⟩,(div_le_iff₀ hpos).mpr ?_, (le_div_iff₀ hpos).mpr ?_⟩
    · change ((m-1 : ℕ) : ℝ) ≤ x * d
      linarith
    · exact he.le.trans h₁.ge

lemma ends_separate {i j : ℕ} (h : i < j) (d : ℕ) : rightEnd d i ≤ leftEnd d j :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

lemma ends_parent (i : ℕ) (d : ℕ) :
    leftEnd d (i/2) ≤ leftEnd (2*d) i ∧ rightEnd (2*d) i ≤ rightEnd d (i/2) ∧
    |middle d (i/2) - middle (2*d) i| ≤ step (2*d)/2 := by
  have h₁ : (2:ℝ) * ((i/2 : ℕ) : ℝ) ≤ i := by exact_mod_cast (show 2 * (i/2) ≤ i by omega)
  have h₂ : (i : ℝ) ≤ 2 * ((i/2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show i ≤ 2 * (i/2) + 1 by omega)
  by_cases hd : d = 0
  · simp [hd, leftEnd, rightEnd, middle, step]
  have hp : 0 < (d : ℝ) := by positivity
  unfold leftEnd rightEnd middle step
  rw [abs_le]
  push_cast
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> linarith

lemma parent_index {N : ℕ} (hN : N = 2*m) (i : Fin N) : i.val/2 < m := by omega

end
end OrourkeSofa.Remote
