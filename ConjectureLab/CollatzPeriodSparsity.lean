module

public import ConjectureLab.CollatzPeriodCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Sparse lengths of positive Collatz cycles

Every linear reading of the shortcut and odd clocks with nonnegative
integer coefficients, at least one positive, has zero upper Banach
density. On arbitrarily long windows the count is bounded by a power
strictly below the square root, uniformly in the window location.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Periods
open Finset

private theorem small_power {k : ℕ} {q : ℝ} (pos : 1 ≤ q)
    (low : ((2:ℝ)^45)^k ≤ q^23) :
    ((97/50 : ℝ)^k)^45 ≤ q^22 := by
  have qp : 0 < q := by linarith
  have coeff : (97/50 : ℝ)^23 ≤ 2^22 := by norm_num
  by_contra! lt
  have b := pow_lt_pow_left₀ lt (by positivity) (show 23 ≠ 0 by decide)
  have c := pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) coeff k) 45
  have d := pow_le_pow_left₀ (by positivity) low 22
  rw [← pow_mul, ← pow_mul, ← pow_mul] at b
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at c
  rw [← pow_mul, ← pow_mul, ← pow_mul] at d
  rw [show 23*(k*45) = k*(45*23) by ring, show 22*(k*45) = 45*(k*22) by ring] at c
  rw [show 23*22 = 22*23 by decide] at d
  exact not_lt_of_ge (c.trans d) b

private theorem ratio_power {k : ℕ} {q : ℝ} (pos : 1 ≤ q)
    (high : q^23 < ((2:ℝ)^45)^(k+1)) :
    (q/2^(k+1))^45 ≤ q^22 := by
  have qp : 0 < q := by linarith
  rw [div_pow, div_le_iff₀ (by positivity),
    show q^45 = q^22*q^23 by rw [← pow_add]]
  rw [← pow_mul, mul_comm 45, pow_mul] at high
  exact mul_le_mul_of_nonneg_left high.le (by positivity)

theorem window_power {α : ℝ} {a b Q A : ℕ} (align : Aligned a b α)
    (w : Window α Q) (s : Finset ℕ)
    (hits : ∀ i ∈ s, A ≤ i ∧ i < A+Q ∧ Reading a b i) :
    s.card^45 ≤ 288^45 * Q^22 := by
  have pos : (1:ℝ) ≤ Q := by exact_mod_cast w.1
  obtain ⟨k, lo, hi⟩ := exists_nat_pow_near (one_le_pow₀ (n := 23) pos)
    (by norm_num : (1:ℝ) < 2^45)
  let M := max ((97/50 : ℝ)^k) ((Q:ℝ)/2^(k+1))
  have mp : M^45 ≤ (Q:ℝ)^22 := by
    unfold M
    rcases le_total ((97/50 : ℝ)^k) ((Q:ℝ)/2^(k+1)) with le | ge
    · rw [max_eq_right le]; exact ratio_power pos hi
    rw [max_eq_left ge]
    exact small_power pos lo
  have left : (97/50 : ℝ)^k ≤ M := le_max_left _ _
  have right : (Q:ℝ)/2^(k+1) ≤ M := le_max_right _ _
  have one : 1 ≤ M := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 97/50)).trans left
  have le : (s.card:ℝ) ≤ 288*M := by
    apply (window_count align w s hits k).trans
    rw [show (8:ℝ)*Q/2^k = 16*((Q:ℝ)/2^(k+1)) by rw [pow_succ]; ring]
    linarith only [one, left, right]
  have bound := pow_le_pow_left₀ (by positivity) le 45
  rw [mul_pow] at bound
  exact_mod_cast (bound.trans (mul_le_mul_of_nonneg_left mp (by positivity : 0 ≤ (288:ℝ)^45)))

/-- Every interval of length Q has at most 288 Q^(22/45) distinct
readings. Such Q exist above every prescribed threshold. -/
theorem strong_windows {a b : ℕ} (pos : 0 < a+b) (N : ℕ) :
    ∃ Q > N, ∀ A : ℕ, ∀ s : Finset ℕ,
      (∀ i ∈ s, A ≤ i ∧ i < A+Q ∧ Reading a b i) →
      s.card^45 ≤ 288^45 * Q^22 := by
  obtain ⟨α, h⟩ := aligned_clock pos
  obtain ⟨Q, lt, w⟩ := h.1.windows N
  exact ⟨Q, lt, fun _ s hits => window_power h w s hits⟩

private theorem extend_window {q Q a b : ℕ} (pos : 0 < Q)
    (local_bound : ∀ A : ℕ, ∀ s : Finset ℕ,
      (∀ i ∈ s, A ≤ i ∧ i < A+Q ∧ Reading a b i) → q*s.card ≤ Q)
    (N A : ℕ) (s : Finset ℕ) (hits : ∀ i ∈ s, A ≤ i ∧ i < A+N ∧ Reading a b i) :
    q*s.card ≤ N+Q := by
  induction N using Nat.strong_induction_on generalizing A s with
  | ind N ih =>
    by_cases le : N ≤ Q
    · apply le_trans (local_bound A s (fun i hi => ?_)) (Nat.le_add_left _ _)
      obtain ⟨lo, high, ok⟩ := hits i hi
      exact ⟨lo, by omega, ok⟩
    let p := fun i => i < A+Q
    have first := local_bound A (s.filter p) (fun i hi => by
      obtain ⟨mem, small⟩ := mem_filter.mp hi
      exact ⟨(hits i mem).1, small, (hits i mem).2.2⟩)
    have last := ih (N-Q) (by omega) (A+Q) (s.filter (fun i => ¬p i)) (fun i hi => by
      obtain ⟨mem, big⟩ := mem_filter.mp hi
      obtain ⟨_, high, ok⟩ := hits i mem
      exact ⟨le_of_not_gt big, by omega, ok⟩)
    rw [← card_filter_add_card_filter_not (s := s) p, Nat.mul_add]
    omega

/-- Counting lengths without multiplicity, uniformly over all translates. -/
theorem zero_density {a b : ℕ} (pos : 0 < a+b) (q : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ A : ℕ, ∀ s : Finset ℕ,
      (∀ i ∈ s, A ≤ i ∧ i < A+N ∧ Reading a b i) → q*s.card ≤ N := by
  obtain ⟨Q, gt, h⟩ := strong_windows pos ((2*q*288)^2)
  have qp : 0 < Q := by omega
  have bound (A : ℕ) (s : Finset ℕ)
      (hits : ∀ i ∈ s, A ≤ i ∧ i < A+Q ∧ Reading a b i) : 2*q*s.card ≤ Q := by
    have c : (2*q*288)^45 ≤ Q^23 := by
      have b := Nat.pow_le_pow_left gt.le 23
      rw [← pow_mul] at b
      by_cases hp : 0 < 2*q*288
      · exact le_trans (Nat.pow_le_pow_right hp (by decide : 45 ≤ 2*23)) b
      rw [show 2*q*288 = 0 by omega, zero_pow (by decide)]
      omega
    have le := Nat.mul_le_mul_left ((2*q)^45) (h A s hits)
    rw [← mul_pow, ← mul_assoc, ← mul_pow] at le
    have e := le.trans (Nat.mul_le_mul_right (Q^22) c)
    rw [← pow_add] at e
    exact le_of_not_gt fun bad => not_lt_of_ge e (Nat.pow_lt_pow_left bad (by decide : 45 ≠ 0))
  refine ⟨Q, fun N hn A s hits => ?_⟩
  have b := extend_window qp bound N A s hits
  rw [Nat.mul_assoc] at b
  omega

end Periods
end ConjectureLab.Collatz
