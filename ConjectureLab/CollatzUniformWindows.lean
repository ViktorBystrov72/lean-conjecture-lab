module

public import ConjectureLab.CollatzWindowScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Short and long intervals of possible Collatz periods

Uniformly in the translate A and the choice of clock, at most
203 H^(95/108) distinct readings occur in a window of length H.
For every H up to 2^4000, the exponent improves to 19/39.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Periods
open Finset

open Packing

variable {ι : Type*} {s : Finset ι} {p u n : ι → ℕ} {a b H A : ℕ} {Q : ℝ}

private theorem long_strip (coeff : 0 < a+b) (inj : Set.InjOn (clock a b p u) ↑s)
    (one : 1 ≤ Q) (box : Span s (clock a b p u) (Q^108))
    (thin : Span s (fun i => gap (p i) (u i)) (2/Q^100)) :
    (s.card:ℝ) ≤ 32*Q^95 := by
  have qp : 0 < Q := by linarith
  have lb := one_le_pow₀ (n := 95) one
  rcases line_or_power coeff inj (by positivity) (by positivity) box thin with area | small | full
  · have eq : 16*Q^108*(2/Q^100) = 32*Q^8 := by
      rw [show Q^108 = Q^8*Q^100 by rw [← pow_add]]
      field_simp
      ring
    rw [eq] at area
    exact area.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (by decide)) (by norm_num))
  · have le : (s.card:ℝ) ≤ 1 := by exact_mod_cast small
    linarith
  by_contra! bad
  have gt : 3*Q^95 < (s.card:ℝ)-1 := by linarith
  have high := pow_lt_pow_left₀ gt (by positivity) (by decide : 16 ≠ 0)
  have low : 16*(2*Q^108)^15*(2/Q^100) ≤ (3*Q^95)^16 := by
    rw [mul_pow, ← pow_mul, mul_pow, ← pow_mul,
      show Q^(108*15) = Q^(95*16)*Q^100 by rw [← pow_add]]
    field_simp
    linarith only [show 0 < Q^(95*16) by positivity]
  exact (not_lt_of_ge (full.trans low)) high

private theorem small_period {r : ℝ} {P : ℕ} (one : 1 ≤ Q) (height : Q^39 ≤ 2^4000)
    (many : 31*Q^19 < r) (horizontal : r*P ≤ 2*Q^39) : P < 2^2049 := by
  have qp : 0 < Q := by linarith
  have bound : Q^20 ≤ 2^2052 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 39 ≠ 0)).mp
    rw [← pow_mul,Nat.mul_comm 20,pow_mul]
    apply (pow_le_pow_left₀ (by positivity) height 20).trans
    rw [← pow_mul,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by decide)
  by_contra! large
  have cast : (2:ℝ)^2049 ≤ P := by
    have h := (Nat.cast_le (α := ℝ)).mpr large
    rwa [Nat.cast_pow,Nat.cast_ofNat] at h
  have aux := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos many cast (by positivity) (lt_of_lt_of_le (by positivity) cast)
  have sub : 2*Q^39 ≤ 31*Q^19*2^2049 := by
    calc
      _ = 2*Q^19*Q^20 := by rw [mul_assoc,← pow_add]
      _ ≤ 2*Q^19*2^2052 := mul_le_mul_of_nonneg_left bound (by positivity)
      _ ≤ _ := by
        rw [show (2:ℝ)^2052 = 2^3*2^2049 by rw [← pow_add],← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith only [show 0 < Q^19 by positivity]
  exact (not_lt_of_ge (horizontal.trans sub)) aux

private theorem short_strip (coeff : 0 < a+b) (inj : Set.InjOn (clock a b p u) ↑s)
    (one : 1 ≤ Q) (height : Q^39 ≤ 2^4000)
    (box : Span s (clock a b p u) (Q^39))
    (thin : Span s (fun i => gap (p i) (u i)) (2/Q^20)) :
    (s.card:ℝ) ≤ 32*Q^19 := by
  have qp : 0 < Q := by linarith
  have lb := one_le_pow₀ (n := 19) one
  have area : 16*Q^39*(2/Q^20) = 32*Q^19 := by
    rw [show Q^39 = Q^19*Q^20 by rw [← pow_add]]
    field_simp
    ring
  by_contra! bad
  have many : 1 < s.card := by
    exact_mod_cast (by linarith : (1:ℝ) < s.card)
  have big : 31*Q^19 < (s.card:ℝ)-1 := by linarith
  have nonneg : (0:ℝ) ≤ s.card-1 := by linarith
  obtain ⟨P,U,pp,width,small⟩ := small_form coeff inj (by positivity) (by positivity) many
    (area.trans_lt bad) box thin
  have low := LogTwoThree.finite_bound pp (small_period one height big width) U
  have full := product_bound nonneg (by positivity : (0:ℝ) ≤ P) (abs_nonneg _)
    (by norm_num : (0:ℝ) ≤ 256) width small low
  have upper : 256*(2*Q^39)^3*(2/Q^20)^2 ≤ (31*Q^19)^5 := by
    rw [mul_pow,div_pow,← pow_mul,← pow_mul,
      show Q^(39*3) = Q^77*Q^(20*2) by rw [← pow_add],mul_pow 31,← pow_mul]
    have c : Q^77 ≤ Q^(19*5) := pow_le_pow_right₀ one (by decide)
    field_simp
    linarith only [c,show 0 ≤ Q^77 by positivity]
  exact (not_lt_of_ge (full.trans upper)) (pow_lt_pow_left₀ big (by positivity) (by decide))


private theorem transfer {m d N : ℕ} (size : Q^m = H)
    (cnt : (N:ℝ) ≤ 203*Q^d) : N^m ≤ 203^m * H^d := by
  have pw := pow_le_pow_left₀ (by positivity) cnt m
  rw [mul_pow,← pow_mul,Nat.mul_comm d,pow_mul,size] at pw
  exact_mod_cast pw

/-- Uniform in the translate, with no restriction on H. -/
theorem uniform_windows (coeff : 0 < a+b) (s : Finset ℕ)
    (hits : ∀ i ∈ s, A ≤ i ∧ i < A+H ∧ Reading a b i) :
    s.card^108 ≤ 203^108 * H^95 := by
  rcases Nat.eq_zero_or_pos H with zero | hp
  · have empty : s = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => by
      obtain ⟨lo,up,_⟩ := hits i hi
      omega
    simp [empty]
  obtain ⟨Q,one,eq⟩ := window_root (m := 108) hp (by decide)
  obtain ⟨n,p,u,sample,data⟩ := samples_exist (fun i hi => (hits i hi).2.2)
  obtain ⟨t,sub,cnt,box,thin⟩ := sample.scaled (A := A) one eq 5 (by
    intro i hi
    obtain ⟨l,h,_⟩ := hits i hi
    rw [← data i hi]
    exact ⟨l,h⟩)
  have light := long_strip coeff (sample.unique.mono sub) one box thin
  change (s.card:ℝ) ≤ 171*Q^95+t.card at cnt
  apply transfer eq
  linarith only [light,cnt]

/-- The cutoff applies only to the length of the window. Its location
and the sizes of the vertices of its cycles are unrestricted. -/
theorem finite_windows (coeff : 0 < a+b) (limit : H ≤ 2^4000) (s : Finset ℕ)
    (hits : ∀ i ∈ s, A ≤ i ∧ i < A+H ∧ Reading a b i) :
    s.card^39 ≤ 203^39 * H^19 := by
  rcases Nat.eq_zero_or_pos H with zero | hp
  · have empty : s = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => by
      obtain ⟨lo,up,_⟩ := hits i hi
      omega
    simp [empty]
  obtain ⟨Q,one,eq⟩ := window_root (m := 39) hp (by decide)
  have height := (Nat.cast_le (α := ℝ)).mpr limit
  rw [Nat.cast_pow,Nat.cast_ofNat,← eq] at height
  obtain ⟨n,p,u,sample,data⟩ := samples_exist (fun i hi => (hits i hi).2.2)
  obtain ⟨t,sub,cnt,box,thin⟩ := sample.scaled (A := A) one eq 1 (by
    intro i hi
    obtain ⟨l,h,_⟩ := hits i hi
    rw [← data i hi]
    exact ⟨l,h⟩)
  have light := short_strip coeff (sample.unique.mono sub) one height box thin
  change (s.card:ℝ) ≤ 171*Q^19+t.card at cnt
  apply transfer eq
  linarith only [light,cnt]

theorem ordinary_windows (s : Finset ℕ)
    (hits : ∀ i ∈ s, A ≤ i ∧ i < A+H ∧ Length step i) :
    s.card^108 ≤ 203^108 * H^95 ∧
    (H ≤ 2^4000 → s.card^39 ≤ 203^39 * H^19) := by
  have h : ∀ i ∈ s, A ≤ i ∧ i < A+H ∧ Reading 1 1 i := by simpa only [ordinary_length] using hits
  exact ⟨uniform_windows (by decide) s h,fun cap => finite_windows (by decide) cap s h⟩

theorem shortcut_windows (s : Finset ℕ)
    (hits : ∀ i ∈ s, A ≤ i ∧ i < A+H ∧ Length shortcut i) :
    s.card^108 ≤ 203^108 * H^95 ∧
    (H ≤ 2^4000 → s.card^39 ≤ 203^39 * H^19) := by
  have h : ∀ i ∈ s, A ≤ i ∧ i < A+H ∧ Reading 1 0 i := by simpa only [shortcut_length] using hits
  exact ⟨uniform_windows (by decide) s h,fun cap => finite_windows (by decide) cap s h⟩

end Periods
end ConjectureLab.Collatz
