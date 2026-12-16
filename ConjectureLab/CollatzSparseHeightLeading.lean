module

public import ConjectureLab.CollatzSparseHeightRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Uniform leading constants for the two directions

The explicit estimate first gives a threshold for any positive
relative error. The final statements have the usual eventual
quantifiers, uniform over all choices of the other parameters.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid

open Filter

noncomputable section

variable {N n k : ℕ} {U v ε c : ℝ}

theorem dyadic_index (h : (2:ℝ)^N ≤ v) :
    ∃ n ≥ N, (2:ℝ)^n ≤ v ∧ v < 2^(n+1) := by
  have pv : 0 ≤ v := le_trans (by positivity) h
  have a : 2^N ≤ ⌊v⌋₊ := Nat.le_floor (by exact_mod_cast h)
  have pf : 0 < ⌊v⌋₊ := (Nat.two_pow_pos _).trans_le a
  refine ⟨Nat.log 2 ⌊v⌋₊,Nat.le_log_of_pow_le (by decide) a,?_,?_⟩
  · exact le_trans (by exact_mod_cast Nat.pow_log_le_self 2 pf.ne') (Nat.floor_le pv)
  by_contra! bad
  have b : 2^(Nat.log 2 ⌊v⌋₊ + 1) ≤ ⌊v⌋₊ := Nat.le_floor (by exact_mod_cast bad)
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊v⌋₊).not_ge b

theorem dyadic_bits (a : (2:ℝ)^n ≤ v) (b : v < 2^(n+1)) :
    (n:ℝ) ≤ bits v ∧ bits v ≤ n+1 := by
  have u := bits_mono (by positivity) a
  have w := bits_mono (lt_of_lt_of_le (by positivity) a) b.le
  rw [bits_two] at u
  rw [bits_two,Nat.cast_succ] at w
  exact ⟨u,w⟩

theorem square_clog (pn : 0 < n) : (Nat.clog 2 n)^2 ≤ 4*n := by
  have a := Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  exact (Nat.pow_le_pow_left a 2).trans (square_log _ pn)

theorem discount_square (pn : 0 < n) :
    (66+21*(Nat.clog 2 n:ℝ))^2 ≤ 128^2 * (n:ℝ) := by
  have c : (Nat.clog 2 n:ℝ)^2 ≤ 4*n := by exact_mod_cast square_clog pn
  have p : (1:ℝ) ≤ n := by exact_mod_cast pn
  nlinarith only [c,p,sq_nonneg ((66:ℝ)-21*Nat.clog 2 n)]

theorem discount_small (ep : 0 < ε) (goal : 128^2 ≤ ε^2*n) :
    (66:ℝ)+21*Nat.clog 2 n ≤ ε*n := by
  have pn : 0 < n := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad,Nat.cast_zero,mul_zero] at goal
    norm_num at goal
  have a := mul_le_mul_of_nonneg_right goal (Nat.cast_nonneg (α:=ℝ) n)
  have b : 0 ≤ ε*n := by positivity
  nlinarith only [discount_square pn,a,b,sq_nonneg ((66:ℝ)+21*Nat.clog 2 n - ε*n)]

/-- An explicit threshold valid for both the description size and
the logarithmic time. -/
theorem Estimate.leading (e : Estimate k U) (un : 0 ≤ U) (ep : 0 < ε)
    (goal : 128^2 ≤ ε^2*N) (low : (2:ℝ)^N ≤ v) (high : v ≤ max (k:ℝ) U) :
    (1-ε)*bits v*U ≤ 8*slope*k := by
  obtain ⟨n,le,a,b⟩ := dyadic_index low
  obtain ⟨lo,hi⟩ := dyadic_bits a b
  have g := goal.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast le : (N:ℝ) ≤ n) (sq_nonneg ε))
  have d := discount_small ep g
  have sub : (n:ℝ) ≤ (↑(n-(65+21*Nat.clog 2 n):ℕ):ℝ) + (65+21*(Nat.clog 2 n:ℝ)) := by
    exact_mod_cast (show n ≤ (n-(65+21*Nat.clog 2 n)) + (65+21*Nat.clog 2 n) by omega)
  have cost : (1-ε)*bits v ≤ (↑(n-(65+21*Nat.clog 2 n):ℕ):ℝ) := by
    linarith only [sub,d,hi,mul_le_mul_of_nonneg_left lo ep.le]
  exact (mul_le_mul_of_nonneg_right cost un).trans (e.rate un (a.trans high))

def minExponent (ε : ℝ) : ℕ := ⌈128^2/ε^2⌉₊

theorem minExponent_spec (ep : 0 < ε) : 128^2 ≤ ε^2*minExponent ε := by
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)

theorem Estimate.leading_at (e : Estimate k U) (un : 0 ≤ U) (ep : 0 < ε)
    (low : (2:ℝ)^minExponent ε ≤ v) (high : v ≤ max (k:ℝ) U) :
    (1-ε)*bits v*U ≤ 8*slope*k :=
  e.leading un ep (minExponent_spec ep) low high

/-- For each C above the leading constant, the bound holds
simultaneously for all arguments described using k segments. -/
theorem direct_rate (hc : 8*slope < c) :
    ∀ᶠ k : ℕ in atTop, ∀ U : ℝ, 0 ≤ U → Estimate k U → bits k * U ≤ c*k := by
  let ε := 1-8*slope/c
  have pos := slope_pos
  have pc : 0 < c := lt_trans (by positivity) hc
  have ep : 0 < ε := sub_pos.mpr ((div_lt_one pc).mpr hc)
  filter_upwards [eventually_ge_atTop (2^minExponent ε)] with k hk
  intro U un e
  have a := e.leading_at un ep (v:=k) (by exact_mod_cast hk) (le_max_left _ _)
  apply le_of_mul_le_mul_left _ (show 0 < 8*slope/c by positivity)
  unfold ε at a
  rw [sub_sub_cancel] at a
  rw [← mul_assoc,← mul_assoc,div_mul_cancel₀ _ pc.ne']
  exact a

/-- For every constant below the reciprocal leading constant the
inverse inequality holds once the logarithmic time is large enough. -/
theorem inverse_rate (hc : c < 1/(8*slope)) :
    ∀ᶠ U : ℝ in atTop, ∀ k : ℕ, Estimate k U → c*U*bits U ≤ k := by
  let ε := 1-c*(8*slope)
  have pos := slope_pos
  have ep : 0 < ε := sub_pos.mpr ((lt_div_iff₀ (by positivity)).mp hc)
  filter_upwards [eventually_ge_atTop ((2:ℝ)^minExponent ε)] with U hu
  intro k e
  have un : 0 ≤ U := le_trans (by positivity) hu
  have a := e.leading_at un ep hu (le_max_right _ _)
  unfold ε at a
  rw [sub_sub_cancel] at a
  apply le_of_mul_le_mul_left _ (show 0 < 8*slope by positivity)
  exact le_trans (by ring_nf; exact le_rfl) a

end
end ConjectureLab.Collatz.Sparse.HeightGrid
