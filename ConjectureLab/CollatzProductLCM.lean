module

public import ConjectureLab.CollatzProductGCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import Mathlib.Data.Nat.Log

/-!
# Packing possible largest factors of a given product

This part is elementary arithmetic of finite sets. No bounds on the
ratio of the largest and smallest elements are assumed.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Products
open Finset

private theorem pair_count (t : ℕ) : 2*t + t*(t-1) = (t+1)*(t+1-1) := by
  cases t with
  | zero => rfl
  | succ t => simp only [Nat.add_sub_cancel]; ring

/-- Inserting a new factor replaces the common multiple by its lcm with
that factor. Each unordered pair is charged for its gcd at most once. -/
theorem lcm_bound {s : Finset ℕ} {P m j : ℕ} (pos : ∀ x ∈ s, 0 < x)
    (div : ∀ x ∈ s, x ∣ P)
    (small : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Nat.gcd x y ^ j ≤ m^2) :
    ∃ L : ℕ, L ∣ P ∧ L ∣ (∏ x ∈ s, x) ∧
      (∏ x ∈ s, x) ^ j ≤ L^j * m^(s.card*(s.card-1)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert x s hx ih =>
    have mem : ∀ y ∈ s, y ∈ insert x s := fun _ h => mem_insert_of_mem h
    have px := pos x (mem_insert_self _ _)
    obtain ⟨L, d, e, ub⟩ := ih (fun y hy => pos y (mem y hy))
      (fun y hy => div y (mem y hy))
      (fun y hy z hz => small y (mem y hy) z (mem z hz))
    have g : Nat.gcd x L ^ j ≤ m^(2*s.card) := by
      have d' := (Nat.gcd_dvd_gcd_of_dvd_right x e).trans (gcd_prod_dvd x s)
      have h := Nat.le_of_dvd (prod_pos (fun y _ => Nat.gcd_pos_of_pos_left y px)) d'
      calc
        _ ≤ (∏ y ∈ s, Nat.gcd x y) ^ j := Nat.pow_le_pow_left h _
        _ = ∏ y ∈ s, Nat.gcd x y ^ j := (prod_pow _ _ _).symm
        _ ≤ ∏ _ ∈ s, m^2 := by
          apply prod_le_prod
          intro y hy
          exact small x (mem_insert_self _ _) y (mem y hy) (by rintro rfl; contradiction)
        _ = _ := by rw [prod_const, pow_mul]
    rw [prod_insert hx, card_insert_of_notMem hx]
    refine ⟨Nat.lcm x L, Nat.lcm_dvd (div x (mem_insert_self _ _)) d,
      (Nat.lcm_dvd_mul _ _).trans (mul_dvd_mul_left x e), ?_⟩
    calc
      _ ≤ x^j * (L^j * m^(s.card*(s.card-1))) := by
        rw [mul_pow]
        exact Nat.mul_le_mul_left _ ub
      _ = (Nat.gcd x L ^ j * Nat.lcm x L ^ j) * m^(s.card*(s.card-1)) := by
        rw [← mul_assoc, ← mul_pow, ← mul_pow, Nat.gcd_mul_lcm]
      _ ≤ (m^(2*s.card) * Nat.lcm x L ^ j) * m^(s.card*(s.card-1)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ g)
      _ = _ := by
        rw [mul_comm _ (Nat.lcm x L ^ j), mul_assoc, ← pow_add, pair_count]

private theorem exponent_bound (j : ℕ) :
    let t := j / 2 + 1
    (j+1)*j + t*(t-1)*4 ≤ t*j*4 := by
  dsimp
  rcases show j = 2*(j/2) ∨ j = 2*(j/2)+1 by omega with e | e
  · generalize j/2 = a at *
    rw [e]
    nlinarith
  · generalize j/2 = a at *
    rw [e]
    nlinarith

theorem bucket_bound {s : Finset ℕ} {P m j : ℕ} (pp : 0 < P) (pm : 1 < m) (pj : 0 < j)
    (low : ∀ x ∈ s, m ≤ x) (div : ∀ x ∈ s, x ∣ P)
    (small : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Nat.gcd x y ^ j ≤ m^2)
    (upper : P^4 < m^(j+1)) : s.card ≤ j / 2 := by
  by_contra! bad
  obtain ⟨t, ts, size⟩ := Finset.exists_subset_card_eq (show j/2+1 ≤ s.card from bad)
  obtain ⟨L, d, _, bound⟩ := lcm_bound (s := t) (P := P) (j := j) (m := m)
    (fun y hy => (Nat.le_of_lt pm).trans (low y (ts hy)))
    (fun y hy => div y (ts hy))
    (fun x hx y hy => small x (ts hx) y (ts hy))
  have b : m^t.card ≤ ∏ x ∈ t, x := by
    rw [← prod_const]
    exact prod_le_prod (fun x hx => low x (ts hx))
  have c : m^(t.card*j) ≤ P^j * m^(t.card*(t.card-1)) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left b j).trans (bound.trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_of_dvd pp d) _)))
  have e : (j+1)*j + t.card*(t.card-1)*4 ≤ t.card*j*4 := by
    rw [show t.card = j/2+1 from size]
    exact exponent_bound _
  have fail : m^(t.card*j*4) < m^((j+1)*j + t.card*(t.card-1)*4) := by
    rw [pow_mul _ _ 4, pow_add, pow_mul _ (j+1), pow_mul _ _ 4]
    apply (Nat.pow_le_pow_left c 4).trans_lt
    rw [mul_pow, ← pow_mul P, Nat.mul_comm j 4, pow_mul P]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left upper pj.ne') (by positivity)
  exact fail.not_ge ((Nat.pow_le_pow_iff_right pm).mpr e)


/-- Within a logarithmic bucket the gcd can consume at most two units
of the common exponent budget. -/
theorem Separated.bucket {A s : Finset ℕ} {P B j : ℕ} (sep : Separated B A)
    (pp : 0 < P) (pj : 0 < j) (sub : s ⊆ A) (big : ∀ x ∈ s, 1 < x ∧ B^j ≤ x)
    (div : ∀ x ∈ s, x ∣ P) (same : ∀ x ∈ s, Nat.log x (P^4) = j) :
    s.card ≤ j / 2 := by
  rcases s.eq_empty_or_nonempty with rfl | ne
  · simp
  let m := s.min' ne
  have hm : m ∈ s := s.min'_mem ne
  have pm := (big m hm).1
  have upper : P^4 < m^(j+1) := by
    rw [← same m hm]
    exact Nat.lt_pow_succ_log_self pm _
  apply bucket_bound pp pm pj (fun x hx => s.min'_le x hx) div _ upper
  intro x hx y hy hxy
  have low : m ≤ min x y := le_min (s.min'_le x hx) (s.min'_le y hy)
  have hi : max x y ^ j ≤ P^4 := by
    have h : max x y ∈ s := by rcases max_choice x y with e | e <;> rwa [e]
    rw [← same _ h]
    exact Nat.pow_log_le_self _ (by positivity)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < m^j by positivity)
  calc
    _ = (Nat.gcd x y * m)^j := (mul_pow _ _ _).symm
    _ ≤ (B * max x y)^j := Nat.pow_le_pow_left
      ((Nat.mul_le_mul_left _ low).trans (sep x (sub hx) y (sub hy) hxy)) _
    _ ≤ m * P^4 := by rw [mul_pow]; exact Nat.mul_le_mul (big m hm).2 hi
    _ ≤ m * m^(j+1) := Nat.mul_le_mul_left _ upper.le
    _ = m^2 * m^j := by rw [pow_succ]; ring

/-- All candidates for the largest entry of a length-`k` factorization
of `P`. Membership alone does not claim the remaining entries exist. -/
def candidates (A : Finset ℕ) (P k : ℕ) : Finset ℕ :=
  A.filter (fun x => x ∣ P ∧ P ≤ x^k)

theorem Separated.candidates_card {A : Finset ℕ} {B P k : ℕ} (sep : Separated B A)
    (pb : 0 < B) (pp : 0 < P) (big : ∀ x ∈ A, 1 < x ∧ B^(4*k) ≤ x) :
    (candidates A P k).card ≤ 8*k^2 := by
  let s := candidates A P k
  let f := fun x => Nat.log x (P^4)
  have maps : Set.MapsTo f (↑s : Set ℕ) ↑(Icc 1 (4*k)) := by
    intro x hx
    obtain ⟨ha, d, h⟩ := mem_filter.mp (show x ∈ candidates A P k from hx)
    have px := (big x ha).1
    have base : x ≤ P^4 :=
      (Nat.le_of_dvd pp d).trans (Nat.le_self_pow (by decide) P)
    change f x ∈ Icc 1 (4*k)
    rw [mem_Icc]
    constructor
    · have e : x^1 < x^(f x + 1) := by
        rw [pow_one]
        exact base.trans_lt (Nat.lt_pow_succ_log_self px _)
      have := (Nat.pow_lt_pow_iff_right px).mp e
      omega
    · apply (Nat.pow_le_pow_iff_right px).mp
      apply (Nat.pow_log_le_self x (show P^4 ≠ 0 by positivity)).trans
      rw [mul_comm 4 k, pow_mul]
      exact Nat.pow_le_pow_left h _
  change s.card ≤ 8*k^2
  rw [card_eq_sum_card_fiberwise maps]
  calc
    _ ≤ ∑ _ ∈ Icc 1 (4*k), 2*k := by
      apply sum_le_sum
      intro j hj
      obtain ⟨pj, hj⟩ := mem_Icc.mp hj
      apply le_trans _ (show j/2 ≤ 2*k by omega)
      apply sep.bucket pp pj
      · exact fun x hx => (mem_filter.mp (mem_filter.mp hx).1).1
      · intro x hx
        have ha := (mem_filter.mp (mem_filter.mp hx).1).1
        exact ⟨(big x ha).1, (Nat.pow_le_pow_right pb hj).trans (big x ha).2⟩
      · exact fun x hx => (mem_filter.mp (mem_filter.mp hx).1).2.1
      · exact fun x hx => (mem_filter.mp hx).2
    _ = _ := by rw [sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]; ring

end Products
end ConjectureLab.Collatz
