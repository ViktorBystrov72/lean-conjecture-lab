module

public import ConjectureLab.Orourke.RemoteSeries

/-!
# Signed binary digits for the distant-turn supremum

The digit program below uses natural arithmetic and the executable
finite test on subsets. It does not take a real-number argument. The
bounds for the signed digits and the remainder are uniform in the length.
-/

@[expose] public section

namespace OrourkeSofa.Remote.Arithmetic

open Discrete RemoteGraph RemoteGrid Filter Topology

def family (n : ℕ) : Finset (Finset (Index n)) := Finset.univ

def radix (n : ℕ) := (family n).card + 1

def score {n : ℕ} (S : Finset (Index n)) : ℕ := if success S then S.card else 0

def total (n : ℕ) := ∑ S ∈ family n, radix n ^ score S

def number (n : ℕ) := Nat.log (radix n) (total n)

def prefixNumber (k : ℕ) := 2^k * number (2^(k+5)) / (8*(2^(k+5))^3)

def signedDigit (k : ℕ) : ℤ := (prefixNumber (k+1) : ℤ) - 2 * prefixNumber k

theorem arithmetic_count {n : ℕ} (hn : 0 < n) : number n = coefficient n := by
  refine leading_digit (family n) score (Nat.lt_succ_self _) ?_ ?_
  · intro S _
    unfold score
    split
    · rename_i h
      exact Finset.le_sup (f := Finset.card) (s := Finset.univ.filter (success (n:=n)))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ S,h⟩)
    · exact Nat.zero_le _
  · obtain ⟨S,hs,hc,_⟩ := integer_witness hn
    exact ⟨S,Finset.mem_univ _,by simp [score,hs,hc]⟩

noncomputable section

def termAt (k : ℕ) : ℝ := 8 * signedDigit k / 2^(k+1)

lemma as_quotient (k : ℕ) :
    prefixNumber k = 2^k * A (k+5) / (8*(2^(k+5))^3) := by
  rw [prefixNumber,arithmetic_count (level_pos _),integer_count (level_pos _),A]

lemma rounded (k : ℕ) :
    8 * (prefixNumber k : ℝ) ≤ 2^k * outer A (k+5) ∧
      2^k * outer A (k+5) < 8 * ((prefixNumber k : ℝ)+1) := by
  have h : 0 < (8*(2^(k+5))^3 : ℕ) := by positivity
  have lo : (prefixNumber k : ℝ) * (8*(2^(k+5))^3) ≤ 2^k * A (k+5) := by
    rw [as_quotient]
    exact_mod_cast Nat.div_mul_le_self (2^k * A (k+5)) (8*(2^(k+5))^3)
  have hi : (2:ℝ)^k * A (k+5) < 8*(2^(k+5))^3 * ((prefixNumber k : ℝ)+1) := by
    rw [as_quotient]
    exact_mod_cast Nat.lt_mul_div_succ (2^k * A (k+5)) h
  rw [outer,← mul_div_assoc,le_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith only [lo,hi]

lemma prefix_zero : prefixNumber 0 = 0 := by
  have h := (rounded 0).1
  have hc : (A 5 : ℝ) ≤ 6 * ((2:ℝ)^5)^3 := by exact_mod_cast cap 5
  have hu : outer A 5 ≤ 6 := (div_le_iff₀ (by positivity : (0:ℝ) < (2^5)^3)).mpr hc
  rw [pow_zero,one_mul,Nat.zero_add] at h
  generalize prefixNumber 0 = p at *
  have small : (p : ℝ) < 1 := by linarith only [h,hu]
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by exact_mod_cast small))

lemma scaled (k : ℕ) :
    8 * (prefixNumber k : ℝ) - 9/4 ≤ (2:ℝ)^k * value ∧
      (2:ℝ)^k * value < 8 * ((prefixNumber k : ℝ)+1) := by
  have h := finite_error (k+5)
  have h₁ := mul_le_mul_of_nonneg_left h.2.1 (by positivity : 0 ≤ (2:ℝ)^k)
  have h₂ := mul_le_mul_of_nonneg_left h.2.2.1 (by positivity : 0 ≤ (2:ℝ)^k)
  rw [show (2:ℝ)^k * (72 / 2^(k+5)) = 9/4 by rw [pow_add]; field_simp; ring] at h₂
  exact ⟨by linarith only [h₂,(rounded k).1],h₁.trans_lt (rounded k).2⟩

theorem digit_range (k : ℕ) : -1 ≤ signedDigit k ∧ signedDigit k ≤ 1 := by
  have hm : outer A (k+1+5) ≤ outer A (k+5) := by
    rw [show k+1+5 = k+5+1 by omega]
    apply sub_nonneg.mp
    rw [← outer_step A refine_step]
    unfold term
    positivity
  have hl := (scaled (k+1)).2
  have hu := (rounded (k+1)).1
  rw [pow_succ] at hl hu
  have il : (2:ℝ) * prefixNumber k < prefixNumber (k+1) + (2:ℝ) := by
    linarith only [(scaled k).1,hl]
  have iu : (prefixNumber (k+1) : ℝ) < 2*prefixNumber k + (2:ℝ) := by
    linarith only [hu,(rounded k).2,mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (2:ℝ)^k)]
  have jl : 2 * prefixNumber k < prefixNumber (k+1) + 2 := by exact_mod_cast il
  have ju : prefixNumber (k+1) < 2 * prefixNumber k + 2 := by exact_mod_cast iu
  unfold signedDigit
  omega

lemma prefix_sum (k : ℕ) :
    ∑ i ∈ Finset.range k, termAt i = 8 * (prefixNumber k : ℝ) / 2^k := by
  induction k with
  | zero => rw [Finset.range_zero,Finset.sum_empty,prefix_zero,Nat.cast_zero,mul_zero,zero_div]
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,termAt,signedDigit,Int.cast_sub,Int.cast_natCast,
      Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,pow_succ]
    field_simp
    ring

theorem precision (k : ℕ) :
    |(∑ i ∈ Finset.range k, termAt i) - value| < 8 / 2^k := by
  rw [prefix_sum,abs_lt]
  have h := scaled k
  constructor <;> field_simp <;> linarith only [h.1,h.2]

lemma summable_terms : Summable termAt := by
  apply Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left 4)
  intro k
  have h : |(signedDigit k : ℝ)| ≤ 1 := by
    rw [abs_le]
    exact_mod_cast digit_range k
  rw [Real.norm_eq_abs,termAt,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 8),
    abs_of_pos (by positivity : (0:ℝ) < 2^(k+1)),pow_succ,one_div_pow]
  field_simp
  linarith

theorem expansion {M : ℝ} (hM : 6 ≤ M) : HasSum termAt (sSup (physicalVolumes M)) := by
  rw [physical_eq hM,volumes_eq hM,← show value = sSup volumes from rfl,
    summable_terms.hasSum_iff_tendsto_nat,tendsto_iff_norm_sub_tendsto_zero]
  have hz : Tendsto (fun k : ℕ => (8:ℝ) / 2^k) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_div_atTop 8
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
    (fun k => norm_nonneg _) (fun k => ?_)
  exact (Real.norm_eq_abs _).trans_le (precision k).le

theorem binary_lub {M : ℝ} (hM : 6 ≤ M) : IsLUB (physicalVolumes M) (∑' k, termAt k) := by
  rw [(expansion hM).tsum_eq,(integer_series hM).2.1]
  exact integer_lub hM

theorem binary_error {M : ℝ} (hM : 6 ≤ M) (k : ℕ) :
    |(∑ i ∈ Finset.range k, termAt i) - sSup (physicalVolumes M)| < 8 / 2^k := by
  rw [physical_eq hM,volumes_eq hM]
  exact precision k

end
end OrourkeSofa.Remote.Arithmetic
