module

public import ConjectureLab.CollatzSparseScaleRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From pairs to actual runs with an explicit loss

Both size parameters are allowed. The reciprocal coefficient is
strictly greater than 2/13, so the latter constant is attainable
with an explicit threshold, including one partial initial pair.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive.Scale

open HeightIncrements Filter

noncomputable section

variable {k j x p t : ℕ} {U v ε c C w : ℝ}

theorem Allowance.uniform (e : Allowance countLimit k U) (un : 0 ≤ U) (ep : 0 < ε)
    (low : (2:ℝ)^minExponent ε ≤ v) (high : v ≤ max (k:ℝ) U) :
    (1-ε)*bits v*U ≤ coefficient*k := by
  obtain ⟨n,le,a,b⟩ := dyadic_index low
  obtain ⟨lo,hi⟩ := dyadic_bits a b
  have g := (minExponent_spec ep).trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast le : (minExponent ε:ℝ) ≤ n) (sq_nonneg ε))
  have pay := discount_small ep g
  have sub : (n:ℝ) ≤ (↑(n-(57+18*Nat.clog 2 n):ℕ):ℝ) + (57+18*(Nat.clog 2 n:ℝ)) := by
    exact_mod_cast (show n ≤ (n-(57+18*Nat.clog 2 n)) + (57+18*Nat.clog 2 n) by omega)
  have cut : (1-ε)*bits v ≤ (↑(n-(57+18*Nat.clog 2 n):ℕ):ℝ) := by
    linarith only [sub,pay,hi,mul_le_mul_of_nonneg_left lo ep.le,
      Nat.cast_nonneg (α:=ℝ) (Nat.clog 2 n)]
  exact (mul_le_mul_of_nonneg_right cut un).trans (e.both un (a.trans high))

theorem direct (hc : coefficient < c) :
    ∀ᶠ k : ℕ in atTop, ∀ U : ℝ, 0 ≤ U → Allowance countLimit k U → bits k*U ≤ c*k := by
  let ε := 1-coefficient/c
  have pc := lt_trans coefficient_pos hc
  have ep : 0 < ε := sub_pos.mpr ((div_lt_one pc).mpr hc)
  filter_upwards [eventually_ge_atTop (2^minExponent ε)] with k hk
  intro U un e
  have a := e.uniform un ep (v:=k) (by exact_mod_cast hk) (le_max_left _ _)
  apply le_of_mul_le_mul_left _ (div_pos coefficient_pos pc)
  unfold ε at a
  rw [sub_sub_cancel] at a
  rw [← mul_assoc,← mul_assoc,div_mul_cancel₀ _ pc.ne']
  exact a

theorem inverse (hc : c < 1/coefficient) :
    ∀ᶠ U : ℝ in atTop, ∀ k : ℕ, Allowance countLimit k U → c*U*bits U ≤ k := by
  let ε := 1-c*coefficient
  have ep : 0 < ε := sub_pos.mpr ((lt_div_iff₀ coefficient_pos).mp hc)
  filter_upwards [eventually_ge_atTop ((2:ℝ)^minExponent ε)] with U hu
  intro k e
  have un : 0 ≤ U := le_trans (by positivity) hu
  have a := e.uniform un ep hu (le_max_right _ _)
  unfold ε at a
  rw [sub_sub_cancel] at a
  apply le_of_mul_le_mul_left _ coefficient_pos
  linarith only [a]

def slack (c : ℝ) := min (1/2) ((1-coefficient*c)/4)

def onset (C c : ℝ) := 2^lengthExponent C (slack c)

theorem slack_spec (hc : c < 1/coefficient) :
    0 < slack c ∧ slack c ≤ 1/2 ∧
      coefficient*c + slack c ≤ (1-slack c)^3 := by
  have a := (lt_div_iff₀ coefficient_pos).mp hc
  have e : 0 < slack c := lt_min (by norm_num) (by linarith only [a])
  have l : slack c ≤ 1/2 := min_le_left _ _
  have q : slack c ≤ (1-coefficient*c)/4 := min_le_right _ _
  have v := mul_nonneg (sq_nonneg (slack c))
    (show 0 ≤ 3-slack c by linarith only [l])
  exact ⟨e,l,by linarith only [q,v]⟩

theorem reciprocal : (2:ℝ)/13 < 1/coefficient :=
  (lt_div_iff₀ coefficient_pos).mpr (by linarith only [coefficient_high])

theorem Allowance.actual (e : Allowance countLimit k (bits (1+(p:ℝ)/w)))
    (hc : c < 1/coefficient) (le : onset C c ≤ p)
    (w1 : 1 ≤ w) (cap : w ≤ C*bits p) (num : k ≤ j+1) :
    c*bits p*bits (bits p) ≤ j := by
  obtain ⟨ep,el,vc⟩ := slack_spec hc
  let ε := slack c
  let U := bits (1 + (p:ℝ)/w)
  unfold onset at le
  obtain ⟨a,_⟩ := length_lower ep le
  obtain ⟨z1,h1,pay,due⟩ := large_bits ep el a
  obtain ⟨low,g⟩ := normalized_lower ep el le w1 cap
  have up : 0 < U := lt_of_lt_of_le (by positivity) g
  have zp : 0 < bits p := by linarith only [z1]
  have hp : 0 ≤ bits (bits p) := zero_le_one.trans h1
  have l : 0 ≤ 1-ε := by linarith only [el]
  have half : bits p / 2 ≤ U :=
    le_trans (by linarith only [mul_le_mul_of_nonneg_right el zp.le]) low
  have h := bits_mono (by positivity) half
  have two : bits 2 = 1 := by simpa using bits_two 1
  rw [bits_div zp (by positivity),two] at h
  have extra : (1-ε)*bits (bits p) ≤ bits U := by linarith only [h,due]
  have u := mul_le_mul low extra (mul_nonneg l hp) up.le
  have bound := mul_le_mul_of_nonneg_left u l
  have main : (1-ε)*bits U*U ≤ coefficient*k := e.uniform up.le ep g (le_max_right _ _)
  have adj := mul_le_mul_of_nonneg_right pay hp
  have lead := mul_le_mul_of_nonneg_right vc (mul_nonneg zp.le hp)
  have step : (k:ℝ) ≤ j+1 := by exact_mod_cast num
  apply le_of_mul_le_mul_left _ coefficient_pos
  unfold ε at bound main
  linarith only [bound,main,lead,adj,h1,coefficient_high,
    mul_le_mul_of_nonneg_left step coefficient_pos.le]

theorem Allowance.return_growth (e : Allowance countLimit k (returning p))
    (hc : c < 1/coefficient) (le : onset 21 c ≤ p) (num : k ≤ j+1) :
    c*bits p*bits (bits p) ≤ j := by
  obtain ⟨a,_⟩ := length_lower (C:=21) (slack_spec hc).1 le
  have z := (large_bits (slack_spec hc).1 (slack_spec hc).2.1 a).1
  unfold returning at e
  exact e.actual hc le (by linarith only [z]) (by linarith only [z]) num

theorem Allowance.forward_growth (e : Allowance countLimit k (forward x p))
    (px : 0 < x) (hc : c < 1/coefficient) (le : onset (h x) c ≤ p) (num : k ≤ j+1) :
    c*bits p*bits (bits p) ≤ j := by
  obtain ⟨a,_⟩ := length_lower (C:=h x) (slack_spec hc).1 le
  have z := (large_bits (slack_spec hc).1 (slack_spec hc).2.1 a).1
  unfold forward at e
  exact e.actual hc le (one_le_h px)
    (le_mul_of_one_le_right (h_nonneg _) (by linarith only [z])) num

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive.Scale
