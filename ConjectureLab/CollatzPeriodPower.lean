module

public import ConjectureLab.CollatzPeriodLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A uniform power bound for positive Collatz periods

For every H, regardless of Diophantine quality, every interval of H
consecutive integers contains at most 6265 H^(73/75) distinct cycle
lengths. The constant is uniform over all nonnegative linear readings.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Periods
open Finset

private theorem horizontal {A H : ℕ} {Q : ℝ} (qp : 0 < Q) (eq : Q^75 = H)
    (s : Finset ℕ) (box : ∀ i ∈ s, A ≤ i ∧ i < A+H)
    (far : ∀ i ∈ s, ∀ j ∈ s, i < j → Q^2 ≤ 4096*((j-i:ℕ):ℝ)) :
    (s.card:ℝ) ≤ 4096*Q^73 + 1 := by
  let f := fun i : ℕ => 4096*((i:ℝ)-A)/Q^2 - 2048*Q^73
  have bound (i : ℕ) (hi : i ∈ s) : |f i| ≤ 2048*Q^73 := by
    obtain ⟨lo, up⟩ := box i hi
    have a : (A:ℝ) ≤ i := by exact_mod_cast lo
    have b : (i:ℝ) < A + H := by exact_mod_cast up
    have c : 4096*((i:ℝ)-A)/Q^2 ≤ 4096*Q^73 := by
      rw [div_le_iff₀ (by positivity), mul_assoc, ← pow_add, eq]
      linarith
    have d := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4096)
      (sub_nonneg.mpr a)) (sq_nonneg Q)
    unfold f
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have sep (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) (lt : i < j) : 1 ≤ |f j-f i| := by
    have c := far i hi j hj lt
    rw [Nat.cast_sub lt.le] at c
    apply le_trans _ (le_abs_self _)
    unfold f
    rw [sub_sub_sub_cancel_right, ← sub_div, ← mul_sub, sub_sub_sub_cancel_right,
      le_div_iff₀ (by positivity), one_mul]
    exact c
  apply (count_separated (by positivity) bound sep).trans_eq
  ring

private theorem vertical {H : ℕ} {Q : ℝ} (qp : 0 < Q) (eq : Q^75 = H)
    (s : Finset ℕ) (e : ℕ → ℝ) (box : ∀ i ∈ s, 0 < e i ∧ 4*H*e i < 1)
    (far : ∀ i ∈ s, ∀ j ∈ s, i < j → 1 ≤ Q^148 * |e j-e i|) :
    (s.card:ℝ) ≤ 4096*Q^73 + 1 := by
  let f := fun i => Q^148 * e i
  have bound (i : ℕ) (hi : i ∈ s) : |f i| ≤ Q^73 := by
    obtain ⟨pos, up⟩ := box i hi
    have b : (H:ℝ)*e i ≤ 1 := by linarith
    unfold f
    rw [abs_of_pos (by positivity), show Q^148 = Q^73 * Q^75 by rw [← pow_add], eq, mul_assoc]
    exact mul_le_of_le_one_right (by positivity) b
  have sep (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) (lt : i < j) : 1 ≤ |f j-f i| := by
    unfold f
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < Q^148)]
    exact far i hi j hj lt
  apply (count_separated (by positivity) bound sep).trans
  linarith [show 0 < Q^73 by positivity]


private theorem thin {a b A H : ℕ} {Q : ℝ} (qp : 0 < Q) (eq : Q^75 = H)
    (pos : 0 < a+b) (s : Finset ℕ) (p u : ℕ → ℕ)
    (hits : ∀ i ∈ s, A ≤ i ∧ i < A+H ∧ i = a*p i+b*u i ∧
      0 < gap (p i) (u i) ∧ 4*H*gap (p i) (u i) < 1) :
    (s.card:ℝ) ≤ 4096*Q^73 + 1 := by
  let e := fun i => gap (p i) (u i)
  have inc (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) (lt : i < j) :
      Increment a b H (j-i) (e j-e i) := by
    obtain ⟨lo, _, ei, pi, ci⟩ := hits i hi
    obtain ⟨_, up, ej, pj, cj⟩ := hits j hj
    apply increment ei ej lt (by omega)
    rw [← abs_of_nonneg (by positivity : (0:ℝ) ≤ 4*H), ← abs_mul, abs_lt]
    have xi := mul_nonneg (by positivity : (0:ℝ) ≤ 4*H) pi.le
    have xj := mul_nonneg (by positivity : (0:ℝ) ≤ 4*H) pj.le
    constructor <;> linarith only [xi, xj, ci, cj]
  by_cases some : ∃ i ∈ s, ∃ j ∈ s, i < j ∧ 4096*((j-i:ℕ):ℝ) ≤ Q^2
  · obtain ⟨i, hi, j, hj, lt, close⟩ := some
    apply vertical qp eq s e (fun t ht => (hits t ht).2.2.2)
    exact fun k hk l hl kl => (inc i hi j hj lt).vertical (inc k hk l hl kl) pos close
  apply horizontal (A := A) qp eq s (fun t ht => ⟨(hits t ht).1, (hits t ht).2.1⟩)
  exact fun i hi j hj lt => le_of_not_gt fun near => some ⟨i, hi, j, hj, lt, near.le⟩

private theorem scale {H : ℕ} {Q : ℝ} (q : 1 ≤ Q) (eq : Q^75 = H)
    {k : ℕ} (hi : (2:ℝ)^k ≤ 8*H) :
    (97/50:ℝ)^k ≤ 8*Q^73 := by
  have qp : 0 < Q := by linarith
  have c : (97/50:ℝ)^75 ≤ 2^73 := by norm_num
  by_contra! bad
  have a := pow_le_pow_left₀ (by positivity) c k
  have b := pow_le_pow_left₀ (by positivity) hi 73
  have d := pow_lt_pow_left₀ bad (by positivity) (by decide : 75 ≠ 0)
  rw [← pow_mul, ← pow_mul, Nat.mul_comm 75, Nat.mul_comm 73, pow_mul, pow_mul] at a
  rw [← eq, mul_pow, ← pow_mul Q, Nat.mul_comm 75, pow_mul] at b
  rw [mul_pow] at d
  exact not_lt_of_ge ((a.trans b).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))) d


/-- Uniform in both the starting point and the length of the interval. -/
theorem all_windows {a b H A : ℕ} (pos : 0 < a+b) (s : Finset ℕ)
    (hits : ∀ i ∈ s, A ≤ i ∧ i < A+H ∧ Reading a b i) :
    s.card^75 ≤ 6265^75 * H^73 := by
  rcases Nat.eq_zero_or_pos H with hz | hp
  · have empty : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => by
      obtain ⟨lo, up, _⟩ := hits i hi
      omega
    simp [empty]
  have ho : (1:ℝ) ≤ H := by exact_mod_cast hp
  let Q := Real.exp (Real.log H / 75)
  have qp : 0 < Q := Real.exp_pos _
  have q : 1 ≤ Q := Real.one_le_exp (div_nonneg (Real.log_nonneg ho) (by norm_num))
  have eq : Q^75 = H := by
    unfold Q
    rw [← Real.exp_nat_mul]
    push_cast
    rw [show 75*(Real.log H/75) = Real.log H by ring, Real.exp_log (by positivity)]
  obtain ⟨r, low, high⟩ := exists_nat_pow_near (by linarith : (1:ℝ) ≤ 4*H)
    (by norm_num : (1:ℝ) < 2)
  have le : (2:ℝ)^(r+1) ≤ 8*H := by rw [pow_succ]; linarith
  obtain ⟨t, p, u, heavy, ok⟩ := split_readings s hits (r+1)
  have light : (t.card:ℝ) ≤ 4096*Q^73 + 1 := by
    apply thin (A := A) qp eq pos t p u
    intro i hi
    obtain ⟨l, j, e, g, lt⟩ := ok i hi
    exact ⟨l, j, e, g, (mul_lt_mul_of_pos_right high g).trans lt⟩
  have bound : (s.card:ℝ) ≤ 6265*Q^73 := by
    linarith only [heavy, light, scale q eq le, one_le_pow₀ (n := 73) q]
  have pow := pow_le_pow_left₀ (by positivity) bound 75
  rw [mul_pow, ← pow_mul, Nat.mul_comm 73, pow_mul, eq] at pow
  exact_mod_cast pow

theorem ordinary_all_windows {H A : ℕ} (s : Finset ℕ)
    (hits : ∀ i ∈ s, A ≤ i ∧ i < A+H ∧ Length step i) :
    s.card^75 ≤ 6265^75 * H^73 :=
  all_windows (a := 1) (b := 1) (A := A) (by decide) s (by
    simpa only [ordinary_length] using hits)

theorem shortcut_all_windows {H A : ℕ} (s : Finset ℕ)
    (hits : ∀ i ∈ s, A ≤ i ∧ i < A+H ∧ Length shortcut i) :
    s.card^75 ≤ 6265^75 * H^73 :=
  all_windows (a := 1) (b := 0) (A := A) (by decide) s (by
    simpa only [shortcut_length] using hits)

end Periods
end ConjectureLab.Collatz
