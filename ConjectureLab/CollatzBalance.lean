module

public import ConjectureLab.CollatzEscape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Positive escape as an exact balance equation

The reciprocal of the normalized orbit height decreases pointwise.
Its limit is the largest nonnegative balanced function below 1/(n+1).
The square is summable and detects the same set of starts.
-/

@[expose] public section
namespace ConjectureLab.Collatz
open Filter Finset

/-- Branch weight raised to p. Here the input zero is included, and
the equation itself forces its mass to vanish for p > 0. -/
def Balance (p : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, (2 : ℝ) ^ p * f n = ((3 : ℝ) ^ oddSteps 1 n) ^ p * f (shortcut n)

theorem balance_iff (p : ℕ) (f : ℕ → ℝ) :
    Balance p f ↔ ∀ n : ℕ, (2 : ℝ) ^ p * f (2*n) = f n ∧
      (2 : ℝ) ^ p * f (2*n+1) = (3 : ℝ) ^ p * f (3*n+2) := by
  have even (n : ℕ) : shortcut (2*n) = n ∧ oddSteps 1 (2*n) = 0 := by
    simp [shortcut, oddSteps]
  have odd (n : ℕ) : shortcut (2*n+1) = 3*n+2 ∧ oddSteps 1 (2*n+1) = 1 := by
    simp [shortcut, oddSteps]
    omega
  constructor
  · intro h n
    constructor
    · simpa only [(even n).1, (even n).2, pow_zero, one_pow, one_mul] using h (2*n)
    · simpa only [(odd n).1, (odd n).2, pow_one] using h (2*n+1)
  · intro h n
    by_cases hn : n % 2 = 0
    · obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hn
      simpa only [(even m).1, (even m).2, pow_zero, one_pow, one_mul] using (h m).1
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2*m+1 := ⟨n/2, by omega⟩
      simpa only [(odd m).1, (odd m).2, pow_one] using (h m).2

theorem Balance.iterate {p : ℕ} {f : ℕ → ℝ} (h : Balance p f) (n k : ℕ) :
    ((2 : ℝ) ^ k) ^ p * f n =
      ((3 : ℝ) ^ oddSteps k n) ^ p * f (orbit shortcut k n) := by
  induction k generalizing n with
  | zero => simp [orbit, oddSteps]
  | succ k ih =>
    rw [Nat.add_comm k 1, shortcut_orbit_add, oddSteps_add, pow_add, pow_add,
      mul_pow, mul_pow, pow_one]
    rw [show orbit shortcut 1 n = shortcut n by rfl]
    rw [mul_right_comm, h n, mul_right_comm, mul_assoc, ih]
    ring

theorem Balance.zero_start {p : ℕ} {f : ℕ → ℝ} (h : Balance p f)
    (hp : 0 < p) : f 0 = 0 := by
  have eq : (2 : ℝ) ^ p * f 0 = f 0 := ((balance_iff _ _).mp h 0).1
  have big : 1 < (2 : ℝ) ^ p := one_lt_pow₀ (by norm_num) hp.ne'
  apply (mul_eq_zero.mp (show ((2 : ℝ) ^ p - 1) * f 0 = 0 by linarith)).resolve_left
  exact sub_ne_zero.mpr big.ne'

/-- No upper bound on f, summability or sign restriction is needed. -/
theorem Balance.zero_of_repeat {p n : ℕ} {f : ℕ → ℝ} (h : Balance p f)
    (hp : 0 < p) (pos : 0 < n) (rep : ¬InjectiveOrbit n) : f n = 0 := by
  obtain ⟨i, k, hk, loop⟩ := (repeated_iff_cycle n).mp rep
  let y := orbit shortcut i n
  have less : (3 : ℝ) ^ oddSteps k y < 2 ^ k := by
    exact_mod_cast cycle_strict_slope (shortcut_positive pos i) hk loop
  have neq := (pow_lt_pow_left₀ less (by positivity) hp.ne').ne'
  have eq := h.iterate y k
  rw [show orbit shortcut k y = y from loop] at eq
  have dead : f y = 0 := (mul_eq_zero.mp (show
      (((2 : ℝ) ^ k) ^ p - ((3 : ℝ) ^ oddSteps k y) ^ p) * f y = 0 by
    rw [sub_mul, eq, sub_self])).resolve_left (sub_ne_zero.mpr neq)
  have first := h.iterate n i
  rw [show f (orbit shortcut i n) = 0 from dead, mul_zero] at first
  exact (mul_eq_zero.mp first).resolve_left (by positivity)

noncomputable def survival (n : ℕ) : ℝ := ⨅ t, (adjusted t n)⁻¹

private theorem inverse_bounded (n : ℕ) :
    BddBelow (Set.range fun t => (adjusted t n)⁻¹) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (inv_pos.mpr (adjusted_pos t n)).le

theorem survival_limit (n : ℕ) :
    Tendsto (fun t => (adjusted t n)⁻¹) atTop (nhds (survival n)) := by
  apply tendsto_atTop_ciInf _ (inverse_bounded n)
  exact fun i _ le => inv_anti₀ (adjusted_pos i n) (adjusted_mono le n)

theorem survival_balance : Balance 1 survival := by
  intro n
  simp only [pow_one]
  have a := ((tendsto_add_atTop_iff_nat 1).mpr (survival_limit n)).const_mul 2
  have b := (survival_limit (shortcut n)).const_mul ((3 : ℝ) ^ oddSteps 1 n)
  apply tendsto_nhds_unique a
  have eq : (fun t => 2 * (adjusted (t+1) n)⁻¹) =
      (fun t => (3 : ℝ) ^ oddSteps 1 n * (adjusted t (shortcut n))⁻¹) := by
    funext t
    rw [Nat.add_comm t 1, adjusted_add, pow_one, orbit, orbit, mul_inv, inv_div]
    ring
  rw [← eq] at b
  exact b

theorem survival_bounds (n : ℕ) : 0 ≤ survival n ∧ survival n ≤ 1 / ((n : ℝ) + 1) := by
  refine ⟨le_ciInf fun t => (inv_pos.mpr (adjusted_pos t n)).le, ?_⟩
  rw [one_div, ← adjusted_zero]
  exact ciInf_le (inverse_bounded n) 0

theorem survival_positive_iff {n : ℕ} (pos : 0 < n) :
    0 < survival n ↔ InjectiveOrbit n := by
  constructor
  · intro lt
    by_contra rep
    exact lt.ne' (survival_balance.zero_of_repeat (by decide) pos rep)
  · intro inj
    refine lt_of_lt_of_le (inv_pos.mpr (show 0 < (n + (1 : ℝ)) * Real.exp 1300 by positivity)) ?_
    exact le_ciInf fun t => inv_anti₀ (adjusted_pos t n) (inj.adjusted_bound pos t)


/-- Every balanced function under the envelope lies below this one. -/
theorem survival_greatest {f : ℕ → ℝ} (h : Balance 1 f)
    (bound : ∀ n : ℕ, f n ≤ 1 / ((n : ℝ) + 1)) (n : ℕ) : f n ≤ survival n := by
  apply le_ciInf
  intro t
  have eq := h.iterate n t
  simp only [pow_one] at eq
  have le := mul_le_mul_of_nonneg_left (bound (orbit shortcut t n))
    (show 0 ≤ (3 : ℝ) ^ oddSteps t n by positivity)
  rw [← eq] at le
  rw [adjusted, inv_div]
  field_simp at le ⊢
  linarith

theorem survival_power (p : ℕ) : Balance p (fun n => survival n ^ p) := by
  intro n
  have h := survival_balance n
  simp only [pow_one] at h
  change (2 : ℝ) ^ p * survival n ^ p = _ * survival (shortcut n) ^ p
  rw [← mul_pow, ← mul_pow, h]

theorem noEscape_iff_balance (p : ℕ) (hp : 0 < p) :
    NoEscape ↔ ∀ f : ℕ → ℝ, Balance p f → ∀ n, f n = 0 := by
  constructor
  · intro no f h n
    rcases Nat.eq_zero_or_pos n with rfl | pos
    · exact h.zero_start hp
    · exact h.zero_of_repeat hp pos (no n pos)
  · intro zero n pos inj
    exact (pow_pos ((survival_positive_iff pos).mpr inj) p).ne'
      (zero _ (survival_power p) n)

theorem survival_square_summable : Summable (fun n => survival n ^ 2) := by
  let b := fun n : ℕ => 2 / ((n : ℝ) + 1)
  have le (n : ℕ) : survival n ^ 2 ≤ b n - b (n+1) := by
    apply le_trans (pow_le_pow_left₀ (survival_bounds n).1 (survival_bounds n).2 2)
    simp only [b, Nat.cast_add, Nat.cast_one]
    field_simp
    linarith [show 0 ≤ (n : ℝ) by positivity]
  apply summable_of_sum_range_le (c := 2) (fun n => sq_nonneg _)
  intro t
  apply le_trans (sum_le_sum fun i _ => le i)
  rw [sum_range_sub' b]
  have zero : b 0 = 2 := by simp [b]
  exact (sub_le_self _ (by unfold b; positivity)).trans zero.le

/-- Escape is equivalent to a probability distribution on the natural
numbers satisfying one linear equation for each atom. -/
def BalancedProbability (f : ℕ → ℝ) : Prop :=
  Balance 2 f ∧ (∀ n, 0 ≤ f n) ∧ HasSum f 1

theorem escape_iff_probability :
    (∃ n, 0 < n ∧ InjectiveOrbit n) ↔ ∃ f, BalancedProbability f := by
  constructor
  · rintro ⟨n, pos, inj⟩
    let S := ∑' k, survival k ^ 2
    have spos : 0 < S := survival_square_summable.tsum_pos (fun _ => sq_nonneg _)
      n (pow_pos ((survival_positive_iff pos).mpr inj) _)
    refine ⟨fun k => survival k ^ 2 / S, ?_, fun _ => by positivity, ?_⟩
    · intro k
      have eq := survival_power 2 k
      dsimp only at eq ⊢
      rw [← mul_div_assoc, ← mul_div_assoc, eq]
    · have sum := survival_square_summable.hasSum.div_const S
      rw [show (∑' k, survival k ^ 2) / S = 1 from div_self spos.ne'] at sum
      exact sum
  · rintro ⟨f, h, _, total⟩
    by_contra! none
    have no : NoEscape := none
    have empty := (noEscape_iff_balance 2 (by decide)).mp no f h
    have eq := total.tsum_eq
    simp [empty] at eq


theorem Balance.residue_mass {f : ℕ → ℝ} {p : ℕ} (h : Balance p f) (hs : Summable f) :
    (2 : ℝ) ^ p * (∑' n, f (2*n)) = ∑' n, f n ∧
    (3 : ℝ) ^ p * (∑' n, f (3*n+2)) = (2 ^ p - 1) * ∑' n, f n := by
  have even : (2 : ℝ) ^ p * (∑' n, f (2*n)) = ∑' n, f n := by
    rw [← tsum_mul_left]
    exact tsum_congr (fun n => ((balance_iff _ _).mp h n).1)
  refine ⟨even, ?_⟩
  have odd : (2 : ℝ) ^ p * (∑' n, f (2*n+1)) = 3 ^ p * (∑' n, f (3*n+2)) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    exact tsum_congr (fun n => ((balance_iff _ _).mp h n).2)
  have split := tsum_even_add_odd (f := f)
    (hs.comp_injective (i := fun i => 2*i) (by intro i j; dsimp; omega))
    (hs.comp_injective (i := fun i => 2*i+1) (by intro i j; dsimp; omega))
  rw [← odd, ← sub_eq_iff_eq_add'.mpr split.symm, mul_sub, even]
  ring

theorem BalancedProbability.proportions {f : ℕ → ℝ} (h : BalancedProbability f) :
    (∑' n, f (2*n)) = 1/4 ∧ (∑' n, f (3*n+2)) = 1/3 := by
  obtain ⟨balance, _, total⟩ := h
  obtain ⟨a, b⟩ := balance.residue_mass total.summable
  rw [total.tsum_eq] at a b
  constructor <;> linarith

end ConjectureLab.Collatz
