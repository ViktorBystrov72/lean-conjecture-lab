module

public import ConjectureLab.CollatzSparseScaleRate
public import ConjectureLab.CollatzSparseScaleSearch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A smaller integer budget for the published interval theorem

The digit length of the run count suffices for the improved exponent.
The minimum with the elementary exponent avoids any dependence on an
external theorem for small counts. No estimate on the locations of
the exceptional intervals enters the search.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive.Scale

open HeightIncrements

noncomputable section

variable {k n x t p d i z : ℕ} {U ε c : ℝ}

def divisor (k : ℕ) :=
  let a := Nat.log 2 k
  a-(57+18*Nat.clog 2 a)

def fixedExponent (k : ℕ) :=
  if divisor k=0 then elementaryExponent k
  else min (elementaryExponent k) (groupCount (13*k) (2*divisor k))

def fixedSearch (k : ℕ) := fastSearch k (fixedExponent k)

theorem saved (f : Allowance countLimit k U) (un : 0 ≤ U) (pos : 0 < divisor k) :
    U ≤ groupCount (13*k) (2*divisor k) := by
  have pk : 0 < k := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad] at pos
    simp [divisor] at pos
  have scale : (2:ℝ)^Nat.log 2 k ≤ k := by exact_mod_cast Nat.pow_log_le_self _ pk.ne'
  have h : (divisor k:ℝ)*U ≤ coefficient*k := f.from_pairs un scale
  have cap : (13:ℝ)*k ≤ 2*(divisor k:ℝ)*groupCount (13*k) (2*divisor k) := by
    exact_mod_cast cover_count (show 0<2*divisor k by positivity) (13*k)
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<2*(divisor k:ℝ))).mp
  linarith only [h,cap,mul_le_mul_of_nonneg_right coefficient_high.le (Nat.cast_nonneg (α:=ℝ) k)]

theorem fixed_bound (ef : RationalIntervalTheorem) (k : ℕ) : RunBound k (fixedExponent k) := by
  rw [fixedExponent]
  split
  · exact elementary_run_bound k
  next ne =>
    apply (elementary_run_bound k).better
    intro x i d t n e px size few
    have low := ef.scale_cover.segment px e few
    exact clock_budget px size (saved low (forward_nonneg _ _) (Nat.pos_of_ne_zero ne))
      (oddSteps_le t x)

theorem fixed_hit (h : fixedSearch k = some z) : 1 < z ∧ Rejoins k z z := (fast_hit h).2

theorem fixed_exclusion (ef : RationalIntervalTheorem) (k : ℕ) :
    fixedSearch k = none ↔ ¬Nontrivial k := (fixed_bound ef k).fast_exclusion

theorem fixed_period (ef : RationalIntervalTheorem) (px : 0 < x) (pp : 0 < p)
    (loop : orbit shortcut p x=x) (few : ABC.valleys p x ≤ k) :
    p < runLimit (fixedExponent k) ∧ ∃ i < p, Minimum (orbit shortcut i x) p ∧
      orbit shortcut i x < fastLimit k (fixedExponent k) := by
  obtain ⟨i,ip,e,h⟩ := rotated px pp loop
  have f := fixed_bound ef k
  exact ⟨e.run_limit f (h.le.trans few),i,ip,e,e.fast f (h.le.trans few)⟩

theorem fixed_small (small : k < 2^57) : fixedExponent k = elementaryExponent k := by
  have h : Nat.log 2 k < 57 := by
    rcases Nat.eq_zero_or_pos k with rfl|pk
    · simp
    exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      ((Nat.pow_log_le_self 2 pk.ne').trans_lt small)
  have r : divisor k = 0 := by unfold divisor; dsimp only; omega
  rw [fixedExponent,ite_eq_left r]

theorem fixed_exclusion_small (small : k < 2^57) :
    fixedSearch k = none ↔ ¬Nontrivial k := by
  rw [fixedSearch,fixed_small small]
  exact fast_elementary k

theorem fixed_rate (ep : 0 < ε) (el : ε < 1) (le : 2^minExponent ε ≤ k) :
    (1-ε)*bits k*((fixedExponent k:ℝ)-1) ≤ 13/2*k := by
  have pk := (Nat.two_pow_pos _).trans_le le
  let N := Nat.log 2 k
  have atN : minExponent ε ≤ N := Nat.le_log_of_pow_le (by decide) le
  have small := discount_small ep ((minExponent_spec ep).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast atN : (minExponent ε:ℝ) ≤ N)
      (sq_nonneg ε)))
  have l : (2:ℝ)^N ≤ k := by exact_mod_cast Nat.pow_log_le_self 2 pk.ne'
  have r : (k:ℝ) < 2^(N+1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by decide) k
  obtain ⟨s,b⟩ := dyadic_bits l r
  have sub : (N:ℝ) ≤ (divisor k:ℝ) + (57+18*(Nat.clog 2 N:ℝ)) := by
    change (N:ℝ) ≤ (↑(N-(57+18*Nat.clog 2 N):ℕ):ℝ) + _
    exact_mod_cast (show N ≤ (N-(57+18*Nat.clog 2 N)) + (57+18*Nat.clog 2 N) by omega)
  have gap : (1-ε)*bits k < divisor k := by
    linarith only [sub,small,b,mul_le_mul_of_nonneg_left s ep.le,
      Nat.cast_nonneg (α:=ℝ) (Nat.clog 2 N)]
  have sn : 0 ≤ (1-ε)*bits k :=
    mul_nonneg (sub_nonneg.mpr el.le) ((Nat.cast_nonneg N).trans s)
  have ps : 0 < divisor k := by exact_mod_cast sn.trans_lt gap
  have bound : 2*divisor k*fixedExponent k ≤ 13*k+2*divisor k := by
    rw [fixedExponent,ite_eq_right ps.ne']
    exact (Nat.mul_le_mul_left _ (min_le_right _ _)).trans (groupCount_cost _ _)
  have cast : 2*(divisor k:ℝ)*fixedExponent k ≤ 13*k+2*divisor k := by exact_mod_cast bound
  rcases le_or_gt (1:ℝ) (fixedExponent k:ℝ) with h|h
  · linarith only [cast,mul_le_mul_of_nonneg_right gap.le (sub_nonneg.mpr h)]
  exact (mul_nonpos_of_nonneg_of_nonpos sn (sub_nonpos.mpr h.le)).trans (by positivity)

theorem fixed_eventual (hc : 13/2 < c) :
    ∀ᶠ k : ℕ in Filter.atTop, bits k*((fixedExponent k:ℝ)-1) ≤ c*k := by
  let ε := 1-(13/2)/c
  have pc : 0 < c := by linarith only [hc]
  have ep : 0 < ε := sub_pos.mpr ((div_lt_one pc).mpr hc)
  have el : ε < 1 := sub_lt_self _ (by positivity)
  filter_upwards [Filter.eventually_ge_atTop (2^minExponent ε)] with k hk
  have a := fixed_rate ep el hk
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<(13/2)/c by positivity)
  unfold ε at a
  rw [sub_sub_cancel] at a
  rw [← mul_assoc,← mul_assoc,div_mul_cancel₀ _ pc.ne']
  exact a

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive.Scale
