module

public import ConjectureLab.CollatzSparsePositiveRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Leading constant per nonempty run of ones

The count of pairs may include one initial run of zeros. The
explicit threshold also absorbs this one-unit discrepancy.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

open HeightIncrements Filter

noncomputable section

variable {k n N j x t p d : ℕ} {U v ε c C w : ℝ}

theorem Bound.uniform (e : Bound k U) (un : 0 ≤ U) (ep : 0 < ε)
    (low : (2:ℝ)^minExponent ε ≤ v) (high : v ≤ max (k:ℝ) U) :
    (1-ε)*bits v*U ≤ leading*k := by
  obtain ⟨n,le,a,b⟩ := dyadic_index low
  obtain ⟨lo,hi⟩ := dyadic_bits a b
  have g := (minExponent_spec ep).trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast le : (minExponent ε:ℝ) ≤ n) (sq_nonneg ε))
  have pay := discount_small ep g
  have sub : (n:ℝ) ≤ (↑(n-(57+20*Nat.clog 2 n):ℕ):ℝ) + (57+20*(Nat.clog 2 n:ℝ)) := by
    exact_mod_cast (show n ≤ (n-(57+20*Nat.clog 2 n)) + (57+20*Nat.clog 2 n) by omega)
  have cut : (1-ε)*bits v ≤ (↑(n-(57+20*Nat.clog 2 n):ℕ):ℝ) := by
    linarith only [sub,pay,hi,mul_le_mul_of_nonneg_left lo ep.le,
      Nat.cast_nonneg (α:=ℝ) (Nat.clog 2 n)]
  exact (mul_le_mul_of_nonneg_right cut un).trans (e.rate un (a.trans high))

theorem direct (hc : leading < c) :
    ∀ᶠ k : ℕ in atTop, ∀ U : ℝ, 0 ≤ U → Bound k U → bits k * U ≤ c*k := by
  let ε := 1-leading/c
  have pos := leading_pos
  have pc := lt_trans pos hc
  have ep : 0 < ε := sub_pos.mpr ((div_lt_one pc).mpr hc)
  filter_upwards [eventually_ge_atTop (2^minExponent ε)] with k hk
  intro U un e
  have a := e.uniform un ep (v:=k) (by exact_mod_cast hk) (le_max_left _ _)
  apply le_of_mul_le_mul_left _ (show 0 < leading/c by positivity)
  unfold ε at a
  rw [sub_sub_cancel] at a
  rw [← mul_assoc,← mul_assoc,div_mul_cancel₀ _ pc.ne']
  exact a

theorem inverse (hc : c < 1/leading) :
    ∀ᶠ U : ℝ in atTop, ∀ k : ℕ, Bound k U → c*U*bits U ≤ k := by
  let ε := 1-c*leading
  have ep : 0 < ε := sub_pos.mpr ((lt_div_iff₀ leading_pos).mp hc)
  filter_upwards [eventually_ge_atTop ((2:ℝ)^minExponent ε)] with U hu
  intro k e
  have un : 0 ≤ U := le_trans (by positivity) hu
  have a := e.uniform un ep hu (le_max_right _ _)
  unfold ε at a
  rw [sub_sub_cancel] at a
  apply le_of_mul_le_mul_left _ leading_pos
  exact le_trans (by ring_nf; exact le_rfl) a

theorem Bound.length (e : Bound k (bits (1 + (p:ℝ)/w)))
    (ep : 0 < ε) (el : ε ≤ 1/2) (le : 2^lengthExponent C ε ≤ p)
    (w1 : 1 ≤ w) (cap : w ≤ C*bits p) :
    (1-ε)^3*bits p*bits (bits p) ≤ leading*k := by
  let U := bits (1 + (p:ℝ)/w)
  obtain ⟨a,_⟩ := length_lower ep le
  obtain ⟨z1,h1,_,pay⟩ := large_bits ep el a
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
  have extra : (1-ε)*bits (bits p) ≤ bits U := by linarith only [h,pay]
  have t := mul_le_mul low extra (mul_nonneg l hp) up.le
  calc
    _ = (1-ε)*(((1-ε)*bits p)*((1-ε)*bits (bits p))) := by ring
    _ ≤ (1-ε)*(U*bits U) := mul_le_mul_of_nonneg_left t l
    _ = (1-ε)*bits U*U := by ring
    _ ≤ _ := e.uniform up.le ep g (le_max_right _ _)

def margin (c : ℝ) := min (1/2) ((1-leading*c)/4)

def threshold (C c : ℝ) := 2^lengthExponent C (margin c)

theorem margin_spec (hc : c < 1/leading) :
    0 < margin c ∧ margin c ≤ 1/2 ∧
      leading*c + margin c ≤ (1-margin c)^3 := by
  have a := (lt_div_iff₀ leading_pos).mp hc
  have e : 0 < margin c := lt_min (by norm_num) (by linarith only [a])
  have l : margin c ≤ 1/2 := min_le_left _ _
  have q : margin c ≤ (1-leading*c)/4 := min_le_right _ _
  have v := mul_nonneg (sq_nonneg (margin c))
    (show 0 ≤ 3-margin c by linarith only [l])
  exact ⟨e,l,by linarith only [q,v]⟩

theorem Bound.actual (e : Bound k (bits (1 + (p:ℝ)/w)))
    (hc : c < 1/leading) (le : threshold C c ≤ p)
    (w1 : 1 ≤ w) (cap : w ≤ C*bits p) (num : k ≤ j+1) :
    c*bits p*bits (bits p) ≤ j := by
  obtain ⟨ep,el,vc⟩ := margin_spec hc
  unfold threshold at le
  have base := e.length ep el le w1 cap
  obtain ⟨a,_⟩ := length_lower ep le
  obtain ⟨z1,h1,pay,_⟩ := large_bits ep el a
  have h := mul_le_mul_of_nonneg_right pay (show 0 ≤ bits (bits p) by linarith only [h1])
  have ne : 0 ≤ bits p * bits (bits p) := mul_nonneg
    (by linarith only [z1]) (zero_le_one.trans h1)
  have lead := mul_le_mul_of_nonneg_right vc ne
  have step : (k:ℝ) ≤ j+1 := by exact_mod_cast num
  apply le_of_mul_le_mul_left _ leading_pos
  linarith only [base,lead,h,h1,leading_upper,mul_le_mul_of_nonneg_left step leading_pos.le]

theorem Bound.return_growth (e : Bound (count x t) (returning p))
    (hc : c < 1/leading) (le : threshold 21 c ≤ p) :
    c*bits p*bits (bits p) ≤ runs x t := by
  have ep := (margin_spec hc).1
  obtain ⟨a,_⟩ := length_lower (C:=21) ep le
  have z := (large_bits ep (margin_spec hc).2.1 a).1
  unfold returning at e
  exact e.actual hc le (by linarith only [z]) (by linarith only [z]) (count_le x t)

theorem Bound.forward_growth (e : Bound (count x t) (forward x p))
    (px : 0 < x) (hc : c < 1/leading) (le : threshold (h x) c ≤ p) :
    c*bits p*bits (bits p) ≤ runs x t := by
  have ep := (margin_spec hc).1
  obtain ⟨a,_⟩ := length_lower (C:=h x) ep le
  have z := (large_bits ep (margin_spec hc).2.1 a).1
  unfold forward at e
  exact e.actual hc le (one_le_h px)
    (le_mul_of_one_le_right (h_nonneg _) (by linarith only [z])) (count_le x t)

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
