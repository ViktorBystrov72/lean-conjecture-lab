module

public import ConjectureLab.CollatzDual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A maximum principle and obstructions for inverse test functions

The midpoint weight (2n+1)^(-2) decreases strictly under the weighted
forward step at both parities. This gives a maximum principle for
signed inverse tests. Long initial odd segments then force arbitrarily
small values on every arithmetic progression.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Dual
open Finset

/-- Choosing a midpoint makes both parity comparisons strict. -/
noncomputable def midpoint (n : ℕ) : ℝ := 1 / (2*(n : ℝ)+1) ^ 2

noncomputable def shifted (n : ℕ) : ℝ :=
  1 / (2*(n : ℝ)+1 + 1/3 ^ oddSteps 1 n) ^ 2

theorem shifted_even (n : ℕ) : 4 * shifted (2*n) = midpoint n := by
  simp [shifted, midpoint, oddSteps]
  field_simp
  ring

theorem shifted_odd (n : ℕ) : 4 * shifted (2*n+1) = 9 * midpoint (3*n+2) := by
  simp [shifted, midpoint, oddSteps]
  field_simp
  ring

theorem shifted_lt (n : ℕ) : shifted n < midpoint n :=
  one_div_lt_one_div_of_lt (by positivity)
    (pow_lt_pow_left₀ (lt_add_of_pos_right _ (by positivity)) (by positivity) (by decide))

theorem midpoint_summable : Summable midpoint := by
  let f := fun n : ℕ => 2 / ((n : ℝ) + 1)
  have le (n : ℕ) : midpoint n ≤ f n - f (n+1) := by
    apply le_trans (one_div_le_one_div_of_le
      (a := ((n : ℝ)+1)^2) (by positivity) (pow_le_pow_left₀ (by positivity)
        (show (n : ℝ)+1 ≤ 2*n+1 by linarith [Nat.cast_nonneg (α := ℝ) n]) 2))
    simp only [f, Nat.cast_add, Nat.cast_one]
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) n]
  apply summable_of_sum_range_le (c := 2) (fun n => by unfold midpoint; positivity)
  intro t
  apply le_trans (sum_le_sum fun i _ => le i)
  rw [sum_range_sub' f]
  have zero : f 0 = 2 := by simp [f]
  exact (sub_le_self _ (by unfold f; positivity)).trans zero.le

theorem nonpositive_test {b : ℕ → ℝ} (pos : ∀ n, 0 ≤ b n)
    (neg : ∀ n, residual b n ≤ 0) (sum : Summable fun n => shifted n * b n) :
    ∀ m, b m = 0 := by
  have rhs := transfer_pairing shifted_even shifted_odd sum
  have zero := rhs.sub (sum.hasSum.mul_left (4 : ℝ))
  rw [sub_self] at zero
  have bound (n : ℕ) :
      4 * ((midpoint n - shifted n) * b n) ≤
        midpoint n * (b (2*n) + oddTerm b n) - 4 * (shifted n * b n) := by
    have h := neg n
    unfold residual at h
    have le := mul_le_mul_of_nonneg_left
      (show 4 * b n ≤ b (2*n) + oddTerm b n by linarith)
      (show 0 ≤ midpoint n by unfold midpoint; positivity)
    linarith
  intro m
  by_contra ne
  have positive : 0 < b m := (pos m).lt_of_ne (Ne.symm ne)
  have strict := zero.summable.tsum_pos (fun i =>
    le_trans (mul_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr (shifted_lt i).le)
      (pos i))) (bound i)) m
    (lt_of_lt_of_le (mul_pos (by norm_num)
      (mul_pos (sub_pos.mpr (shifted_lt m)) positive)) (bound m))
  exact strict.ne' zero.tsum_eq

/-- A one-sided residual forces the sign of the test, provided only
its negative part is integrable against the shifted weight. -/
theorem maximum_principle {b : ℕ → ℝ} (sign : ∀ n, 0 ≤ residual b n)
    (sum : Summable fun n => shifted n * max (-b n) 0) : ∀ n, 0 ≤ b n := by
  let c := fun n => max (-b n) 0
  have neg (n : ℕ) : residual c n ≤ 0 := by
    have h := sign n
    unfold residual oddTerm at *
    simp only [c]
    split <;> split at h <;> try contradiction
    all_goals
      rcases le_total (-b n) 0 with le | le
      · rw [max_eq_right le]
        linarith [le_max_right (-b (2*n)) 0, le_max_right (-b (2*(n/3)+1)) 0]
      · rw [max_eq_left le]
        linarith [le_max_left (-b (2*n)) 0, le_max_left (-b (2*(n/3)+1)) 0]
  intro n
  have eq := nonpositive_test (fun i => le_max_right (-b i) 0) neg sum n
  linarith [show -b n ≤ 0 by rw [← eq]; exact le_max_left _ _]


theorem shifted_summable_of_bound {b : ℕ → ℝ} {B : ℝ} (pos : ∀ n, 0 ≤ b n)
    (bound : ∀ n, b n ≤ B) : Summable fun n => shifted n * b n := by
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (by unfold shifted; positivity) (pos n))
    _ (midpoint_summable.mul_right B)
  exact fun n => mul_le_mul (shifted_lt n).le (bound n) (pos n)
    (by unfold midpoint; positivity)

theorem bounded_nonneg {b : ℕ → ℝ} {B : ℝ} (sign : ∀ n, 0 ≤ residual b n)
    (bound : ∀ n, |b n| ≤ B) : ∀ n, 0 ≤ b n := by
  apply maximum_principle sign
  apply shifted_summable_of_bound (B := B) (fun n => le_max_right _ _)
  exact fun n => max_le ((neg_le_abs _).trans (bound n)) ((abs_nonneg _).trans (bound n))

/-- In fact even equality in the periodic obstruction leaves only
the identically zero test. -/
theorem periodic_zero {q : ℕ} {b : ℕ → ℝ} (pos : 0 < q)
    (h : Period q b) (sign : ∀ n, 0 ≤ residual b n) : ∀ n, b n = 0 := by
  let B := ∑ i ∈ range q, |b i|
  have bound (n : ℕ) : |b n| ≤ B := by
    rw [← h.reduce n]
    exact single_le_sum (f := fun i => |b i|) (fun _ _ => abs_nonneg _)
      (mem_range.mpr (Nat.mod_lt _ pos))
  have nonneg := bounded_nonneg sign bound
  have eq := no_periodic_strict pos h sign
  exact nonpositive_test nonneg (fun n => (eq n).le)
    (shifted_summable_of_bound nonneg (fun n => (le_abs_self _).trans (bound n)))

theorem step_bound {b : ℕ → ℝ} (pos : ∀ n, 0 ≤ b n) (sign : ∀ n, 0 ≤ residual b n)
    (n : ℕ) : b n ≤ (if n % 2 = 0 then 4 else (4 / 9 : ℝ)) * b (shortcut n) := by
  by_cases he : n % 2 = 0
  · have h := sign (n/2)
    have extra : 0 ≤ oddTerm b (n/2) := by
      rw [oddTerm]
      split
      · exact mul_nonneg (by norm_num) (pos _)
      · exact le_rfl
    rw [residual, show 2*(n/2) = n by omega] at h
    simp only [shortcut, he, ↓reduceIte]
    linarith
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2*m+1 := ⟨n/2, by omega⟩
    have h := sign (3*m+2)
    rw [residual, oddTerm_eq] at h
    rw [ite_eq_right he, shortcut, ite_eq_right he, show (3*(2*m+1)+1)/2 = 3*m+2 by omega]
    linarith [pos (2*(3*m+2))]

theorem prefix_bound {b : ℕ → ℝ} (pos : ∀ n, 0 ≤ b n) (sign : ∀ n, 0 ≤ residual b n)
    (n r : ℕ) : b n ≤ 4 ^ r * b (orbit shortcut r n) := by
  induction r generalizing n with
  | zero => simp [orbit]
  | succ r ih =>
    rw [orbit, pow_succ', mul_assoc]
    apply le_trans (step_bound pos sign n)
    apply mul_le_mul _ (ih _) (pos _) (by norm_num)
    split <;> norm_num

theorem odd_bound {b : ℕ → ℝ} (pos : ∀ n, 0 ≤ b n) (sign : ∀ n, 0 ≤ residual b n)
    {n k : ℕ} (run : 2 ^ k ∣ n+1) :
    b n ≤ (4/9 : ℝ) ^ k * b (orbit shortcut k n) := by
  induction k generalizing n with
  | zero => simp [orbit]
  | succ k ih =>
    obtain ⟨v, hv⟩ := run
    rw [pow_succ, mul_right_comm] at hv
    have odd : n % 2 ≠ 0 := by omega
    have eq : 2 * (shortcut n + 1) = 3 * (n+1) := by simp [shortcut, odd]; omega
    have next : 2 ^ k ∣ shortcut n + 1 := by
      refine ⟨v*3, ?_⟩
      rw [← mul_assoc]
      omega
    rw [orbit, pow_succ', mul_assoc]
    apply le_trans (step_bound pos sign n)
    rw [ite_eq_right odd]
    exact mul_le_mul_of_nonneg_left (ih next) (by norm_num)


private theorem linear_lift {c : ℕ} (odd : c % 2 = 1) (k A B : ℕ) :
    ∃ t : ℕ, B ≤ t ∧ t < B + 2 ^ k ∧ 2 ^ k ∣ c*t + A := by
  induction k with
  | zero => exact ⟨B, le_rfl, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨t, lo, hi, u, eq⟩ := ih
    rw [pow_succ]
    by_cases even : u % 2 = 0
    · refine ⟨t, lo, by omega, u/2, ?_⟩
      rw [mul_assoc, show 2*(u/2) = u by omega, eq]
    · refine ⟨t + 2 ^ k, by omega, by omega, (u+c)/2, ?_⟩
      rw [mul_assoc, show 2*((u+c)/2) = u+c by omega, mul_add, mul_add, add_right_comm,
        eq, mul_comm c (2 ^ k)]

/-- Every progression has a subprogression forcing k consecutive
odd decisions after the initial binary precision of the step q. -/
theorem progression_run {q r d : ℕ} (part : q = 2 ^ r * d) (odd : d % 2 = 1)
    (a k B : ℕ) :
    ∃ t : ℕ, B ≤ t ∧ t < B + 2 ^ k ∧ ∀ j : ℕ,
      2 ^ k ∣ orbit shortcut r (a + q * (t + 2 ^ k * j)) + 1 := by
  have c : 3 ^ oddSteps r a * d % 2 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod, odd]
    simp
  obtain ⟨t, lo, hi, lift⟩ := linear_lift c k (orbit shortcut r a + 1) B
  refine ⟨t, lo, hi, fun j => ?_⟩
  rw [part, Nat.add_comm a, Nat.mul_assoc, orbit_shortcut_affine, ← Nat.mul_assoc,
    Nat.mul_add, Nat.add_assoc _ (orbit shortcut r a), Nat.add_right_comm]
  apply Nat.dvd_add lift
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

/-- A bounded inverse test with nonnegative residual has arbitrarily
small values on an entire subprogression of every progression. -/
theorem progression_bound {q r d : ℕ} {b : ℕ → ℝ} {C : ℝ}
    (part : q = 2 ^ r * d) (odd : d % 2 = 1) (sign : ∀ n, 0 ≤ residual b n)
    (bound : ∀ n, |b n| ≤ C) (a k B : ℕ) :
    ∃ t : ℕ, B ≤ t ∧ t < B + 2 ^ k ∧ ∀ j : ℕ,
      b (a + q * (t + 2 ^ k * j)) ≤ 4 ^ r * ((4/9 : ℝ) ^ k * C) := by
  have pos := bounded_nonneg sign bound
  obtain ⟨t, lo, hi, run⟩ := progression_run part odd a k B
  refine ⟨t, lo, hi, fun j => ?_⟩
  apply le_trans (prefix_bound pos sign _ r)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans (odd_bound pos sign (run j))
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (bound _)) (by positivity)

theorem progression_small {q : ℕ} {b : ℕ → ℝ} {C : ℝ} (step : 0 < q)
    (sign : ∀ n, 0 ≤ residual b n) (bound : ∀ n, |b n| ≤ C)
    (a B : ℕ) {ε : ℝ} (eps : 0 < ε) :
    ∃ k t : ℕ, B ≤ t ∧ t < B + 2 ^ k ∧ ∀ j : ℕ, b (a + q * (t + 2 ^ k * j)) < ε := by
  obtain ⟨r, d, odd, part⟩ := two_part q step
  have geo := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (4/9 : ℝ) by norm_num) (by norm_num)
  have lim : Filter.Tendsto (fun k : ℕ => (4 : ℝ)^r * ((4/9)^k*C)) Filter.atTop (nhds 0) := by
    simpa using (geo.mul_const C).const_mul ((4 : ℝ)^r)
  obtain ⟨k, small⟩ := (lim.eventually (gt_mem_nhds eps)).exists
  obtain ⟨t, lo, hi, narrow⟩ := progression_bound part odd sign bound a k B
  exact ⟨k, t, lo, hi, fun j => lt_of_le_of_lt (narrow j) small⟩

end Dual
end ConjectureLab.Collatz
