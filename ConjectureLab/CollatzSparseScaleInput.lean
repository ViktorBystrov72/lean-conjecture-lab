module

public import ConjectureLab.CollatzSparseScaleBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A simultaneous interval premise for the three rational frames

PolynomialIntervalTheorem is the restricted specialization of the
research manuscript Polynomially many scales for varying rational
systems of linear forms, Theorem 1. It includes the zero-subsum
description of each distinguished space, EF Lemma 15.3. In contrast
to the published fixed-system interval premise, the same finite
set must work for all dimensions up to m and all the listed weights.
The implication between the two premises is not assumed.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid

open Finset HeightIncrements

noncomputable section

variable {m n t d x i : ℕ}

/-- The parameter P of the polynomial interval manuscript at
dimension cap m and exponent 1/(8192 m). -/
def polynomialCut (m : ℕ) : ℕ := 2^84 * m^8 * (103 + Nat.clog 2 (m^13))

def polynomialScales (m : ℕ) : ℕ := if m < 2 then 0 else 3*polynomialCut m

/-- Sum zero at each place, with sum of the three ranges at most one. -/
def RangeNormalized (w : Triple n) : Prop :=
  (∑ i, w.arch i) = 0 ∧ (∑ i, w.threeAdic i) = 0 ∧
  (∑ i, w.twoAdic i) = 0 ∧
  ∀ i j k a b c, (w.arch i - w.arch a) + (w.threeAdic j - w.threeAdic b) +
    (w.twoAdic k - w.twoAdic c) ≤ 1

/-- External premise using natural logarithms for the height parameter.
The structured space may depend on the individual system and weights.
The finite set E is chosen before the system, the weights and Q. -/
def PolynomialIntervalTheorem : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ E : Finset ℕ, E.card ≤ polynomialCut m ∧
    ∀ n : ℕ, 2 ≤ n → n ≤ m → ∀ (o : Fin n) (L : Systems n) (w : Triple n),
    RangeNormalized w → ∃ T : Submodule ℚ (Fin n → ℚ), Structured T ∧
      ∀ (Q : ℝ), 1 < Q → (2:ℝ)^(polynomialCut m) ≤ Real.log Q →
      ∀ a : ℕ, (2:ℝ)^a ≤ Real.log Q → Real.log Q < 2^(a+1) →
      ∀ v : Fin n → ℚ, v ∉ T → L.height o w Q v ≤ Q^(-(1/(8192*(m:ℝ)))) → a ∈ E

theorem Positive.Valid.range_normalized {G : Grid n} (ok : Positive.Valid G) :
    RangeNormalized (Positive.levels G).weights := by
  obtain ⟨h₁,h₂,h₃,_⟩ := ok.admissible
  refine ⟨h₁,h₂,h₃,?_⟩
  obtain ⟨lo,hi⟩ := gamma_range
  have flags (i : Fin n) : 0 ≤ G.flags i ∧ G.flags i ≤ 1 := by
    unfold Grid.flags
    split
    · exact ok.cost
    norm_num
  have arch (i j : Fin n) :
      (Positive.levels G).arch i - (Positive.levels G).arch j ≤ 3 := by
    simp only [Positive.levels]
    linarith only [ok.nA i,ok.nA j,ok.nB i,ok.nB j,ok.sums i,ok.sums j,
      (flags i).2,(flags j).1,mul_le_mul_of_nonneg_right lo (ok.nB i),
      mul_le_mul_of_nonneg_right hi (ok.nB j)]
  have third (i j : Fin n) :
      (Positive.levels G).threeAdic i - (Positive.levels G).threeAdic j ≤ 2 := by
    simp only [Positive.levels]
    linarith only [ok.nA i,ok.nB i,ok.nB j,ok.sums i,
      mul_le_mul_of_nonneg_right hi (ok.nB i),mul_le_mul_of_nonneg_right lo (ok.nB j)]
  have bound (i : Fin n) :
      -3 ≤ (Positive.levels G).twoAdic i ∧ (Positive.levels G).twoAdic i ≤ 0 := by
    simp only [Positive.levels]
    split <;> constructor <;> linarith only [ok.saved.1,ok.saved.2,ok.nA i,ok.nB i,
      ok.nA (Positive.prior i),ok.nB (Positive.prior i),ok.sums i,ok.sums (Positive.prior i)]
  intro i j k a b c
  simp only [Triple.weights,center]
  linarith only [arch i a,third j b,(bound k).2,(bound c).1]

theorem log_parameter_bounds (t : ℕ) : 4*(t:ℝ) ≤ Real.log (parameter t) ∧
    Real.log (parameter t) ≤ 8*(t:ℝ) := by
  have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have b := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
  rw [Real.log_inv] at b
  rw [parameter,Real.log_pow]
  push_cast
  constructor <;> linarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) t),
    mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) t)]

theorem parameter_index (pt : 0 < t) :
    (2:ℝ)^(Nat.log 2 t+2) ≤ Real.log (parameter t) ∧
      Real.log (parameter t) < 2^(Nat.log 2 t+4) := by
  obtain ⟨l,u⟩ := log_parameter_bounds t
  have h : (2:ℝ)^Nat.log 2 t ≤ t := by exact_mod_cast Nat.pow_log_le_self 2 pt.ne'
  have r : (t:ℝ) < 2^(Nat.log 2 t+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) t
  rw [pow_add,pow_add]
  rw [pow_succ] at r
  constructor <;> linarith only [l,u,h,r]

def translatedIndices (P : ℕ) (E : Finset ℕ) : Finset ℕ :=
  range P ∪ E.image (fun i => i-2) ∪ E.image (fun i => i-3)

theorem translated_card {P : ℕ} {E : Finset ℕ} (card : E.card ≤ P) :
    (translatedIndices P E).card ≤ 3*P := by
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add (card_range _).le (card_image_le.trans card))) (card_image_le.trans card)).trans
  omega

theorem translated_hit {P : ℕ} {E : Finset ℕ} (pt : 0 < t)
    (found : (2:ℝ)^P ≤ Real.log (parameter t) →
      ∀ a : ℕ, (2:ℝ)^a ≤ Real.log (parameter t) → Real.log (parameter t) < 2^(a+1) → a ∈ E) :
    Nat.log 2 t ∈ translatedIndices P E := by
  rcases lt_or_ge (Nat.log 2 t) P with small|large
  · exact mem_union_left _ (mem_union_left _ (mem_range.mpr small))
  obtain ⟨low,high⟩ := parameter_index pt
  have use := found ((pow_le_pow_right₀ (by norm_num)
    (show P ≤ Nat.log 2 t+2 by omega)).trans low)
  rcases lt_or_ge (Real.log (parameter t)) (2^(Nat.log 2 t+3)) with lt|le
  · exact mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨_,use _ low lt,Nat.add_sub_cancel _ _⟩))
  exact mem_union_right _ (mem_image.mpr ⟨_,use _ le high,Nat.add_sub_cancel _ _⟩)

theorem Small.bounded_parameter {o : Fin n} {w : Triple n} {z : Fin n → ℤ}
    (s : Small o w t z) (nz : Nondegenerate z) (hn : 0 < n) (le : n ≤ m) :
    (chosen o).height o w (parameter t) (rational z) ≤
      (parameter t)^(-(1/(8192*(m:ℝ)))) := by
  rw [chosen_height]
  have one : 1 ≤ parameter t := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  refine (s.twisted_bound nz).trans (Real.rpow_le_rpow_of_exponent_le one ?_)
  exact neg_le_neg (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast le) (by norm_num)))

theorem initial_le_polynomial (pm : 0 < m) : Positive.Scale.initial m ≤ polynomialCut m := by
  have step : Nat.clog 2 m ≤ m :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n:=m)).le
  have h : 15*m ≤ 2^84*m^8 :=
    Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (by decide : 8≠0) _)
  unfold polynomialCut
  apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity))
  unfold Positive.Scale.initial
  omega

theorem PolynomialIntervalTheorem.cover (pi : PolynomialIntervalTheorem) :
    Positive.Scale.Cover polynomialScales := by
  intro m pm
  rcases lt_or_ge m 2 with small|large
  · obtain rfl : m=1 := by omega
    exact ⟨∅,by simp,Positive.Scale.empty_cover⟩
  obtain ⟨E,card,hit⟩ := pi m large
  refine ⟨_,by rw [polynomialScales,ite_eq_right large.not_gt]; exact translated_card card,?_⟩
  intro n d x t le px path gain
  have hn := Positive.Scale.large_dimension path px gain
  have pt : 0 < t := by
    by_contra! u
    obtain rfl := Nat.eq_zero_of_le_zero u
    simp only [orbit,Nat.cast_zero] at gain
    linarith only [gain,h_nonneg x]
  by_cases long : 2^14*n ≤ t
  swap
  · have u := Positive.Scale.short_index
      ((lt_of_not_ge long).trans_le (Nat.mul_le_mul_left _ le)) pt
    exact mem_union_left _ (mem_union_left _
      (mem_range.mpr ((mem_range.mp u).trans_le (initial_le_polynomial pm))))
  obtain ⟨T⟩ := path.expand (by omega)
  obtain ⟨j,fe,fo,c⟩ := Positive.Scale.active path px pt long gain
  have fit : Positive.Scale.Fits n x t j := ⟨hn,pt,fe,fo,c⟩
  let G := Positive.Scale.mesh T j
  let o := G.first
  let w := (Positive.levels G).weights
  obtain ⟨U,st,good⟩ := hit n hn le o (chosen o) w (fit.valid T).range_normalized
  have pq : 1 < parameter t := by
    unfold parameter
    exact one_lt_pow₀ (by norm_num) (by omega)
  refine translated_hit pt fun cut a u v => good _ pq cut a u v (rational T.Z)
    (T.nondeg.outside_space st.equation) ?_
  exact (fit.boxes T).small.bounded_parameter T.nondeg (by omega) le

end
end ConjectureLab.Collatz.Sparse.HeightGrid
