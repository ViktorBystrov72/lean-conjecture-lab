module

public import ConjectureLab.CollatzCompression
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A finite test with an unbounded threshold for escaping orbits

Normalize x + 1 by the slope of the shortcut prefix. This gives a
nondecreasing quantity whose boundedness characterizes injective
trajectories. The same comparison occurs in the odd-run exclusion test.
-/

@[expose] public section
namespace ConjectureLab.Collatz
open Finset

/-- The cumulative affine correction, including the initial x + 1. -/
noncomputable def adjusted (t x : ℕ) : ℝ :=
  2 ^ t * ((orbit shortcut t x : ℝ) + 1) / 3 ^ oddSteps t x

@[simp] theorem adjusted_zero (x : ℕ) : adjusted 0 x = x + (1 : ℝ) := by
  simp [adjusted, orbit, oddSteps]

theorem adjusted_pos (t x : ℕ) : 0 < adjusted t x := by
  unfold adjusted
  positivity

theorem adjusted_add (a b x : ℕ) :
    adjusted (a + b) x =
      2 ^ a / 3 ^ oddSteps a x * adjusted b (orbit shortcut a x) := by
  simp only [adjusted, shortcut_orbit_add, oddSteps_add, pow_add]
  ring

/-- Odd steps leave the normalized value fixed. Only even steps increase it. -/
theorem adjusted_step (t x : ℕ) :
    let y := orbit shortcut t x
    adjusted (t+1) x = adjusted t x *
      (1 + if y % 2 = 0 then 1 / ((y : ℝ) + 1) else 0) := by
  dsimp only
  have local_step (n : ℕ) : adjusted 1 n =
      ((n : ℝ) + 1) * (1 + if n % 2 = 0 then 1 / ((n : ℝ) + 1) else 0) := by
    change (2 : ℝ) ^ 1 * ((shortcut n : ℝ) + 1) / 3 ^ oddSteps 1 n = _
    by_cases h : n % 2 = 0
    · have eq : 2 * (shortcut n : ℝ) = n := by
        exact_mod_cast (show 2 * shortcut n = n by simp [shortcut, h]; omega)
      simp [h, oddSteps]
      rw [mul_add ((n : ℝ) + 1), mul_one, mul_inv_cancel₀ (by positivity)]
      linarith
    · have eq : 2 * (shortcut n : ℝ) = 3 * (n : ℝ) + 1 := by
        exact_mod_cast (show 2 * shortcut n = 3 * n + 1 by simp [shortcut, h]; omega)
      simp only [h, oddSteps, ↓reduceIte, pow_one, add_zero, mul_one]
      linarith
  rw [adjusted_add, local_step]
  unfold adjusted
  ring

theorem adjusted_mono {t T : ℕ} (le : t ≤ T) (x : ℕ) : adjusted t x ≤ adjusted T x := by
  induction le with
  | refl => exact le_rfl
  | step i ih =>
    apply le_trans ih
    rw [adjusted_step]
    apply le_mul_of_one_le_right (adjusted_pos _ _).le
    apply le_add_of_nonneg_right
    split <;> positivity

theorem adjusted_lower (t x : ℕ) : x + (1 : ℝ) ≤ adjusted t x := by
  simpa using adjusted_mono (Nat.zero_le t) x


theorem adjusted_exp_bound (t x : ℕ) :
    adjusted t x ≤ (x + (1 : ℝ)) * Real.exp
      (∑ i ∈ range t, 1 / ((orbit shortcut i x : ℝ) + 1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [adjusted_step, sum_range_succ, Real.exp_add, ← mul_assoc]
    apply mul_le_mul ih _ _ (by positivity)
    · apply le_trans _ (Real.add_one_le_exp _)
      rw [add_comm 1]
      apply add_le_add_left
      split
      · exact le_rfl
      · positivity
    · split <;> positivity

/-- The correction is bounded uniformly along any nonrepeating orbit. -/
theorem InjectiveOrbit.adjusted_bound {n : ℕ} (inj : InjectiveOrbit n)
    (pos : 0 < n) (t : ℕ) :
    adjusted t n ≤ (n + (1 : ℝ)) * Real.exp 1300 := by
  exact le_trans (adjusted_exp_bound t n)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (orbit_reciprocal_sum pos inj t))
      (by positivity))

/-- Every positive cycle has a strictly contracting slope over a full lap. -/
theorem cycle_strict_slope {n k : ℕ} (pos : 0 < n) (long : 0 < k)
    (loop : orbit shortcut k n = n) :
    3 ^ oddSteps k n < 2 ^ k := by
  have h := (shortcut_envelope k n).1
  rw [loop] at h
  have le := Nat.le_of_mul_le_mul_right h pos
  have even : 2 ∣ 2 ^ k := Nat.pow_dvd_pow 2 (show 1 ≤ k from long)
  have odd : 3 ^ oddSteps k n % 2 = 1 := by rw [Nat.pow_mod]; simp
  omega

theorem adjusted_laps {n k : ℕ} (loop : orbit shortcut k n = n) (i : ℕ) :
    adjusted (k * i) n = ((2 : ℝ) ^ k / 3 ^ oddSteps k n) ^ i * (n + (1 : ℝ)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ, Nat.add_comm, adjusted_add, loop, ih, pow_succ', mul_assoc]


theorem repeated_iff_cycle (n : ℕ) :
    ¬InjectiveOrbit n ↔ ∃ i k : ℕ, 0 < k ∧
      orbit shortcut k (orbit shortcut i n) = orbit shortcut i n := by
  constructor
  · intro rep
    obtain ⟨a, b, same, diff⟩ := Function.not_injective_iff.mp rep
    obtain ⟨i, j, lt, eq⟩ : ∃ i j : ℕ, i < j ∧ orbit shortcut i n = orbit shortcut j n := by
      rcases lt_or_gt_of_ne diff with h | h
      · exact ⟨a, b, h, same⟩
      · exact ⟨b, a, h, same.symm⟩
    refine ⟨i, j-i, by omega, ?_⟩
    rw [← shortcut_orbit_add, Nat.add_sub_of_le lt.le, eq]
  · rintro ⟨i, k, pos, loop⟩ inj
    rw [← shortcut_orbit_add] at loop
    have := inj loop
    omega

/-- A repetition causes unbounded correction, however long the transient. -/
theorem repeated_adjusted_unbounded {n : ℕ} (pos : 0 < n)
    (rep : ¬InjectiveOrbit n) (B : ℝ) :
    ∃ t : ℕ, B < adjusted t n := by
  obtain ⟨i, k, long, loop⟩ := (repeated_iff_cycle n).mp rep
  let y := orbit shortcut i n
  let C := (2 : ℝ) ^ k / 3 ^ oddSteps k y
  have growth : 1 < C := by
    apply (one_lt_div (by positivity : 0 < (3 : ℝ) ^ oddSteps k y)).mpr
    exact_mod_cast cycle_strict_slope (shortcut_positive pos i) long loop
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (B / adjusted i n) growth
  refine ⟨i + k * r, ?_⟩
  have exact_growth : adjusted (i + k * r) n = C ^ r * adjusted i n := by
    rw [adjusted_add, adjusted_laps loop]
    unfold C y adjusted
    ring
  rw [exact_growth]
  exact (div_lt_iff₀ (adjusted_pos _ _)).mp hr

/-- An orbit escapes every finite set precisely when its correction
is bounded. In the injective case even the bound is uniform in n. -/
theorem injectiveOrbit_iff_adjusted {n : ℕ} (pos : 0 < n) :
    InjectiveOrbit n ↔ ∃ B : ℝ, ∀ t : ℕ, adjusted t n ≤ B := by
  refine ⟨fun h => ⟨_, h.adjusted_bound pos⟩, ?_⟩
  rintro ⟨B, bound⟩
  by_contra rep
  obtain ⟨t, lt⟩ := repeated_adjusted_unbounded pos rep B
  exact not_lt_of_ge (bound t) lt


/-- No positive orbit escapes to infinity. This permits extra cycles. -/
def NoEscape : Prop := ∀ n : ℕ, 0 < n → ¬InjectiveOrbit n

theorem injectiveOrbit_iff_escape (n : ℕ) :
    InjectiveOrbit n ↔ ∀ B : ℕ, ∃ j : ℕ, ∀ i ≥ j, B ≤ orbit shortcut i n := by
  constructor
  · intro inj B
    induction B with
    | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
    | succ B ih =>
      obtain ⟨j, high⟩ := ih
      by_cases hit : ∃ k, orbit shortcut k n = B
      · obtain ⟨k, eq⟩ := hit
        refine ⟨j+k+1, fun i le => ?_⟩
        have bound := high i (by omega)
        have neq : orbit shortcut i n ≠ B := by
          intro same
          have := inj (same.trans eq.symm)
          omega
        omega
      · refine ⟨j, fun i le => ?_⟩
        have bound := high i le
        have neq : orbit shortcut i n ≠ B := fun e => hit ⟨i, e⟩
        omega
  · intro escape
    by_contra rep
    obtain ⟨i, k, long, loop⟩ := (repeated_iff_cycle n).mp rep
    have laps (r : ℕ) : orbit shortcut (i + k*r) n = orbit shortcut i n := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc, shortcut_orbit_add (i + _), ih, loop]
    obtain ⟨j, high⟩ := escape (orbit shortcut i n + 1)
    have large := Nat.le_mul_of_pos_left j long
    have := high (i + k*j) (by omega)
    rw [laps] at this
    omega

/-- It suffices to test the integers below B for this particular threshold. -/
def CorrectionTest (B t : ℕ) : Prop :=
  ∀ u : Fin B, B * 3 ^ oddSteps t u.val ≤ 2 ^ t * (orbit shortcut t u.val + 1)

theorem correctionTest_iff (B t : ℕ) :
    CorrectionTest B t ↔ ∀ x : ℕ, (B : ℝ) ≤ adjusted t x := by
  constructor
  · intro test x
    by_cases lt : x < B
    · have check : B * 3 ^ oddSteps t x ≤ 2 ^ t * (orbit shortcut t x + 1) :=
        test ⟨x, lt⟩
      unfold adjusted
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast check
    · apply le_trans _ (adjusted_lower _ _)
      have ge : (B : ℝ) ≤ x := by exact_mod_cast le_of_not_gt lt
      linarith
  · intro test u
    have check := test u.val
    unfold adjusted at check
    rw [le_div_iff₀ (by positivity)] at check
    exact_mod_cast check


/-- A single finite integer test per threshold, with the time allowed to
depend on the threshold. This does not exclude a second positive cycle. -/
theorem noEscape_iff_correctionTest :
    NoEscape ↔ ∀ B : ℕ, ∃ t : ℕ, CorrectionTest B t := by
  constructor
  · intro no B
    have bounded_window (x : ℕ) : ∃ t : ℕ, (B : ℝ) ≤ adjusted t x := by
      by_cases pos : 0 < x
      · obtain ⟨t, ht⟩ := repeated_adjusted_unbounded pos (no x pos) B
        exact ⟨t, ht.le⟩
      · have zero (t : ℕ) : orbit shortcut t 0 = 0 ∧ oddSteps t 0 = 0 := by
          induction t with
          | zero => exact ⟨rfl, rfl⟩
          | succ t ih => exact ih
        refine ⟨B, ?_⟩
        rw [show x = 0 by omega, adjusted, (zero B).1, (zero B).2]
        simp only [Nat.cast_zero, zero_add, mul_one, pow_zero, div_one]
        exact_mod_cast (show B ≤ 2 ^ B from (Nat.lt_pow_self (by decide)).le)
    choose t ht using bounded_window
    refine ⟨(range B).sup t, fun u => ?_⟩
    have bound := le_trans (ht u.val) (adjusted_mono
      (le_sup (f := t) (mem_range.mpr u.isLt)) u.val)
    unfold adjusted at bound
    rw [le_div_iff₀ (by positivity)] at bound
    exact_mod_cast bound
  · intro tests n pos inj
    obtain ⟨B, hB⟩ := exists_nat_gt ((n + (1 : ℝ)) * Real.exp 1300)
    obtain ⟨t, test⟩ := tests B
    exact not_lt_of_ge (le_trans ((correctionTest_iff B t).mp test n)
      (inj.adjusted_bound pos t)) hB


/-- The integer comparison used by run_clock_floor, at a time chosen
so the available width and the tested threshold differ by at most two. -/
def RunFloor (B v t : ℕ) : Prop :=
  3 ^ v * B ≤ 2 ^ t ∧ 2 ^ t ≤ 3 ^ v * (2 * B) ∧
    ∀ u : Fin (2 * B),
      3 ^ oddSteps t u.val ≤ 3 ^ v * (orbit shortcut t u.val + 1)

/-- The very same floor as in the arrival problem also detects escape
when its threshold B grows. This is not a claim about actual arrivals. -/
theorem noEscape_iff_runFloor :
    NoEscape ↔ ∀ B : ℕ, 0 < B → ∃ V : ℕ, ∀ v ≥ V, ∃ t, RunFloor B v t := by
  rw [noEscape_iff_correctionTest]
  constructor
  · intro tests B pos
    obtain ⟨V, test⟩ := tests (2 * B)
    refine ⟨V, fun v large => ?_⟩
    obtain ⟨t, lo, hi⟩ := exists_nat_pow_near
      (show 1 ≤ 3 ^ v * (2*B) from Nat.succ_le_of_lt (by positivity)) (show 1 < (2 : ℕ) by decide)
    have le : V ≤ t := by
      have pow : 2 ^ V < 2 ^ (t+1) :=
        Nat.lt_of_le_of_lt (Nat.le_trans
          (Nat.le_trans (Nat.pow_le_pow_left (show 2 ≤ 3 by decide) V)
            (Nat.pow_le_pow_right (by decide) large))
          (Nat.le_mul_of_pos_right _ (by omega))) hi
      by_contra short
      exact not_lt_of_ge (Nat.pow_le_pow_right (by decide) (by omega)) pow
    rw [pow_succ, Nat.mul_comm 2 B, ← Nat.mul_assoc] at hi
    refine ⟨t, by omega, lo, fun u => ?_⟩
    have late : CorrectionTest (2*B) t := (correctionTest_iff _ _).mpr
      fun x => le_trans ((correctionTest_iff _ _).mp test x) (adjusted_mono le x)
    have enough := Nat.le_trans (late u) (Nat.mul_le_mul_right _ lo)
    rw [Nat.mul_comm (3 ^ v), Nat.mul_assoc (2 * B) (3 ^ v)] at enough
    exact Nat.le_of_mul_le_mul_left enough (by omega)
  · intro floors B
    by_cases pos : 0 < B
    · obtain ⟨V, hV⟩ := floors B pos
      obtain ⟨t, lo, _, test⟩ := hV V (le_refl _)
      refine ⟨t, fun u => ?_⟩
      have h : 3 ^ oddSteps t u.val ≤ 3 ^ V * (orbit shortcut t u.val + 1) :=
        test ⟨u.val, by omega⟩
      have le := Nat.mul_le_mul_left B h
      rw [← Nat.mul_assoc, Nat.mul_comm B (3 ^ V)] at le
      exact Nat.le_trans le (Nat.mul_le_mul_right _ lo)
    · exact ⟨0, fun u => False.elim (by have := u.isLt; omega)⟩

/-- If there are no escaping starts, the ratio 2^L / 3^v for *any*
successful meeting must tend to infinity with v, uniformly in the
length k of the odd run. -/
theorem NoEscape.run_delay (no : NoEscape) (B : ℕ) (pos : 0 < B) :
    ∃ V, ∀ v ≥ V, ∀ k L, RunArrival v k L → 3 ^ v * B < 2 ^ L := by
  obtain ⟨V, blocks⟩ := noEscape_iff_runFloor.mp no B pos
  refine ⟨V+1, fun v large k L hit => ?_⟩
  obtain ⟨t, lo, hi, test⟩ := blocks v (by omega)
  obtain ⟨p, j, u, h, R, time, _, count, land, gap, _⟩ :=
    run_clock_cut (by omega : 0 < v) hit
  have late := run_clock_floor hi test count land gap
  exact Nat.lt_of_le_of_lt lo (Nat.pow_lt_pow_right (by decide) (by omega))


theorem CorrectionTest.mono {B t T : ℕ} (test : CorrectionTest B t) (later : t ≤ T) :
    CorrectionTest B T :=
  (correctionTest_iff B T).mpr fun x =>
    le_trans ((correctionTest_iff _ _).mp test x) (adjusted_mono later x)

/-- Transfer a *single finite threshold test* to a simultaneous exclusion
on all sufficiently divisible original starts, uniformly in k. -/
theorem CorrectionTest.run_cut_floor {B t v p u h R : ℕ} (test : CorrectionTest B t)
    (wide : 2 ^ t ≤ 3 ^ v * B) (count : oddSteps p u = v + h)
    (land : orbit shortcut p u = R) (edge : R + 1 < 3 ^ h) :
    3 ^ v * B < 2 ^ p := by
  by_contra! small
  let T := max t p
  have width : 2 ^ T ≤ 3 ^ v * B := by
    dsimp only [T]
    rcases le_total t p with le | le
    · rwa [max_eq_right le]
    · rwa [max_eq_left le]
  have pos : 0 < B := Nat.pos_of_mul_pos_left
    (Nat.lt_of_lt_of_le (by positivity) width)
  have check (x : Fin B) : 3 ^ oddSteps T x.val ≤ 3 ^ v * (orbit shortcut T x.val + 1) := by
    have le := Nat.le_trans (test.mono (le_max_left t p) x) (Nat.mul_le_mul_right _ width)
    rw [Nat.mul_comm (3 ^ v), Nat.mul_assoc B (3 ^ v)] at le
    exact Nat.le_of_mul_le_mul_left le pos
  exact not_lt_of_ge (le_max_right t p) (run_clock_floor width check count land edge)

/-- The all-odd prefix of the lifted rival needs to pay for the lower
bound on the cut. A further strict factor 2^J is gained in this way. -/
theorem CorrectionTest.run_delay {B t v k L J : ℕ} (test : CorrectionTest B t)
    (wide : 2 ^ t ≤ 3 ^ v * B) (hv : 0 < v)
    (gain : ∀ j : Fin J, 3 ^ j.val ≤ 2 ^ j.val * B) (hit : RunArrival v k L) :
    3 ^ v * B * 2 ^ J < 2 ^ L := by
  obtain ⟨p, j, u, h, R, time, _, count, land, edge, _, cost⟩ := run_clock_cut hv hit
  have floor := test.run_cut_floor wide count land edge
  rw [time, Nat.add_comm j, pow_add, Nat.pow_add 3 v] at cost
  have enough : J ≤ j := by
    by_contra! lt
    have le := Nat.mul_le_mul_left (3 ^ v) (gain ⟨j, lt⟩)
    change 3 ^ v * 3 ^ j ≤ 3 ^ v * (2 ^ j * B) at le
    rw [Nat.mul_comm (2 ^ j), ← Nat.mul_assoc] at le
    have := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le cost le)
    omega
  rw [time, Nat.add_comm j, pow_add]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right floor (by positivity))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) enough))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- A concrete unconditional bound from the first 256 auxiliary starts.
It covers all lengths k and all sufficiently divisible n. -/
theorem run_delay_twentyTwo {v k L : ℕ} (hv : 46 ≤ v) (hit : RunArrival v k L) :
    3 ^ v * 2 ^ 22 < 2 ^ L := by
  have check : CorrectionTest 256 80 := by unfold CorrectionTest; decide
  have wide : 2 ^ 80 ≤ 3 ^ v * 256 := le_trans
    (show 2 ^ 80 ≤ 3 ^ 46 * 256 by decide)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hv))
  have bound := check.run_delay (J := 14) wide (by omega) (by decide) hit
  rw [Nat.mul_assoc] at bound
  exact bound

end ConjectureLab.Collatz
