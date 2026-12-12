module

public import ConjectureLab.CollatzBernstein
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Real limits do not determine the 2-adic residues

An exact dyadic recurrence gives aperiodic words with a prescribed
real Bernstein value. See arXiv:2101.12747v1, the inference after (16)
and Lemma 24. These examples concern real branch compositions, not
integer counterexamples to the Collatz conjecture.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Bernstein
open Filter

/-- The absolute real state at time t is numerator d t / 2^(t+1).
Use the one branch if that state is strictly below two. -/
def numerator (d : ℕ) : ℕ → ℕ
  | 0 => d
  | t+1 =>
    let r := numerator d t
    if r < 2 * 2 ^ (t+1) then 3 * r - 2 ^ (t+1) else r

def dyadic (d : ℕ) : Word :=
  fun t => decide (numerator d t < 2 * 2 ^ (t+1))

def Seed (d : ℕ) : Prop := d = 3 ∨ d = 5

theorem Seed.invariant {d : ℕ} (hd : Seed d) (t : ℕ) :
    2 ^ (t+1) < numerator d t ∧ 2 * numerator d t ≤ 5 * 2 ^ (t+1) ∧
      numerator d t % 2 = 1 := by
  induction t with
  | zero => rcases hd with rfl | rfl <;> decide
  | succ t ih =>
    have even : 2 ∣ 2 ^ (t+1) := Nat.pow_dvd_pow 2 (show 1 ≤ t+1 by omega)
    rw [pow_succ 2 (t+1), numerator]
    split <;> omega

theorem Seed.after_zero {d : ℕ} (hd : Seed d) {t : ℕ}
    (zero : dyadic d t = false) : dyadic d (t+1) = true ∧ dyadic d (t+2) = true := by
  have inv := hd.invariant t
  simp only [dyadic, decide_eq_false_iff_not] at zero
  have one : numerator d (t+1) = numerator d t := by simp [numerator, zero]
  have next : numerator d (t+1) < 2 * 2 ^ (t+1+1) := by
    rw [pow_succ 2 (t+1)]
    omega
  constructor
  · exact decide_eq_true next
  · apply decide_eq_true
    rw [numerator, ite_eq_left next, pow_succ 2 (t+2), pow_succ 2 (t+1)]
    omega

theorem Seed.three_steps {d : ℕ} (hd : Seed d) (t : ℕ) :
    ones (dyadic d) t + 2 ≤ ones (dyadic d) (t+3) := by
  rw [ones, ones, ones]
  cases h : dyadic d t with
  | false =>
    rw [(hd.after_zero h).1, (hd.after_zero h).2]
    simp
  | true =>
    cases h' : dyadic d (t+1) with
    | false =>
      rw [(hd.after_zero h').1]
      simp
    | true => simp

theorem Seed.density {d : ℕ} (hd : Seed d) (t : ℕ) :
    2 * (t / 3) ≤ ones (dyadic d) t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases short : t < 3
    · omega
    · have grow := hd.three_steps (t-3)
      rw [Nat.sub_add_cancel (by omega : 3 ≤ t)] at grow
      have := ih (t-3) (by omega)
      omega

theorem Seed.identity {d : ℕ} (hd : Seed d) (t : ℕ) :
    3 ^ ones (dyadic d) t * d = numerator d t + 2 * offset (dyadic d) t := by
  induction t with
  | zero => simp [ones, numerator, offset]
  | succ t ih =>
    have inv := hd.invariant t
    rw [ones, offset, numerator, pow_add, mul_right_comm _ _ d, ih]
    by_cases bit : numerator d t < 2 * 2 ^ (t+1)
    · simp only [dyadic, bit, ↓reduceIte, decide_true, Bool.toNat_true, pow_one, one_mul]
      rw [pow_succ 2 t] at *
      omega
    · simp [dyadic, bit]

theorem Seed.cast_identity {d : ℕ} (hd : Seed d) (t : ℕ) :
    (3 : ℝ) ^ ones (dyadic d) t * d = numerator d t + 2 * (offset (dyadic d) t : ℝ) := by
  exact_mod_cast hd.identity t

theorem Seed.remainder {d : ℕ} (hd : Seed d) (t : ℕ) :
    value (dyadic d) t + (d : ℝ) / 2 =
      numerator d t / (2 * (3 : ℝ) ^ ones (dyadic d) t) := by
  unfold value
  field_simp
  linarith [hd.cast_identity t]

theorem Seed.error_bound {d : ℕ} (hd : Seed d) (t : ℕ) :
    value (dyadic d) t + (d : ℝ) / 2 ≤ 10 * (8 / 9 : ℝ) ^ (t / 3) := by
  rw [hd.remainder, div_pow]
  have le2 : (2 : ℝ) ^ (t+1) ≤ 8 * 8 ^ (t / 3) := by
    calc (2 : ℝ) ^ (t+1)
      _ ≤ 2 ^ (3 + 3 * (t / 3)) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = _ := by rw [pow_add, pow_mul]; norm_num
  have le3 : (9 : ℝ) ^ (t/3) ≤ 3 ^ ones (dyadic d) t := by
    calc (9 : ℝ) ^ (t/3)
      _ = 3 ^ (2 * (t/3)) := by rw [pow_mul]; norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (hd.density t)
  have le : 2 * (numerator d t : ℝ) ≤ 5 * 2 ^ (t+1) := by
    exact_mod_cast (hd.invariant t).2.1
  rw [← mul_div_assoc, ← mul_div_mul_left (10 * 8 ^ (t / 3)) (9 ^ (t/3)) (show (2 : ℝ) ≠ 0 by norm_num)]
  apply div_le_div₀ <;> first | positivity | linarith

theorem Seed.hasValue {d : ℕ} (hd : Seed d) :
    HasValue (dyadic d) (-(d : ℝ) / 2) := by
  have grow : Tendsto (fun t : ℕ => t / 3) atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    exact eventually_atTop.2 ⟨3*m, fun t ge => by omega⟩
  have geo := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (8 / 9 : ℝ) by norm_num) (by norm_num)
  have upper : Tendsto (fun t : ℕ => 10 * (8 / 9 : ℝ) ^ (t / 3)) atTop (nhds 0) := by
    simpa using (geo.comp grow).const_mul 10
  have squeeze : Tendsto (fun t => value (dyadic d) t + (d : ℝ) / 2) atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper _ hd.error_bound
    intro t
    change 0 ≤ value (dyadic d) t + _
    rw [hd.remainder]
    positivity
  simpa only [zero_sub, neg_div, add_sub_cancel_right, HasValue] using
    squeeze.sub_const ((d : ℝ) / 2)


theorem Seed.follow {d : ℕ} (hd : Seed d) (t : ℕ) :
    Bernstein.follow (dyadic d) t (-(d : ℝ) / 2) =
      -(numerator d t : ℝ) / 2 ^ (t+1) := by
  rw [Bernstein.follow, pow_succ]
  field_simp
  linarith [hd.cast_identity t]

theorem Seed.distinct {d : ℕ} (hd : Seed d) {i j : ℕ} (lt : i < j) :
    Bernstein.follow (dyadic d) i (-(d : ℝ) / 2) ≠
      Bernstein.follow (dyadic d) j (-(d : ℝ) / 2) := by
  intro same
  rw [hd.follow, hd.follow, div_eq_div_iff (by positivity) (by positivity), neg_mul,
    neg_mul, neg_inj] at same
  have eq : numerator d i * 2 ^ (j + 1) = numerator d j * 2 ^ (i + 1) := by
    exact_mod_cast same
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le lt.le
  rw [show i + k + 1 = k + (i + 1) by omega, pow_add, ← mul_assoc] at eq
  have odd := (hd.invariant (i+k)).2.2
  rw [← Nat.eq_of_mul_eq_mul_right (by positivity) eq] at odd
  have even : 2 ∣ numerator d i * 2 ^ k :=
    dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (show 1 ≤ k by omega)) _
  omega

theorem Seed.aperiodic {d : ℕ} (hd : Seed d) : Aperiodic (dyadic d) := by
  intro i j lt same
  have left := hd.hasValue.tail i
  rw [same] at left
  exact hd.distinct lt (tendsto_nhds_unique left (hd.hasValue.tail j))

/-- A real value with even denominator despite stable residues at all
binary precisions. There is no residue of -3/2 even modulo two. -/
theorem even_denominator :
    Aperiodic (dyadic 3) ∧ HasValue (dyadic 3) (-3/2) ∧
      (∀ m : ℕ, ∃! r : ℕ, r < 2 ^ m ∧ ∀ t ≥ m, Residue (dyadic 3) m r t) ∧
      (∀ r : ℕ, ¬2 ∣ 2 * r + 3) := by
  have seed : Seed 3 := Or.inl rfl
  exact ⟨seed.aperiodic, by simpa using seed.hasValue, stable_residues _, by intro r; omega⟩


/-- Start with 0, then code the dyadic state 5/2. -/
def mismatch : Word
  | 0 => false
  | t+1 => dyadic 5 t

theorem mismatch_example :
    Aperiodic mismatch ∧ HasValue mismatch (-5) ∧
      (∀ t ≥ 1, Residue mismatch 1 0 t) ∧ ¬Residue mismatch 1 1 1 := by
  have tail : drop 1 mismatch = dyadic 5 := by
    funext t
    rw [drop, Nat.add_comm]
    rfl
  have seed : Seed 5 := Or.inr rfl
  refine ⟨aperiodic_of_drop (k := 1) ?_, ?_, ?_, by unfold Residue; decide⟩
  · rw [tail]
    exact seed.aperiodic
  · rw [← hasValue_drop_iff mismatch 1, tail]
    have eq : follow mismatch 1 (-5) = -5/2 := by
      norm_num [follow, ones, offset, mismatch]
    rw [eq]
    simpa using seed.hasValue
  · exact fun _ le => (residue_iff le).mpr (by unfold Residue; decide)

/-- Put two copies of the block 110 before the mismatched branch. -/
def repeated : Word := fun t =>
  if t < 6 then decide (t % 3 ≠ 2) else mismatch (t-6)

/-- Equal real states after two different nonempty prefixes of an
aperiodic word. The discrepancy from the ordinary negative cycle
is visible at bit 6, or modulo 128. -/
theorem repeated_example :
    Aperiodic repeated ∧ HasValue repeated (-5) ∧
      follow repeated 3 (-5) = -5 ∧ follow repeated 6 (-5) = -5 ∧
      follow repeated 7 (-5) = -5/2 ∧
      (∀ t ≥ 7, Residue repeated 7 59 t) ∧ ¬Residue repeated 7 123 7 := by
  have tail : drop 6 repeated = mismatch := by
    funext t
    simp [drop, repeated]
  have three : follow repeated 3 (-5) = -5 := by
    norm_num [follow, show ones repeated 3 = 2 by decide, show offset repeated 3 = 5 by decide]
  have six : follow repeated 6 (-5) = -5 := by
    norm_num [follow, show ones repeated 6 = 4 by decide, show offset repeated 6 = 85 by decide]
  refine ⟨aperiodic_of_drop (k := 6) ?_, ?_, three, six, ?_, ?_, by unfold Residue; decide⟩
  · rw [tail]
    exact mismatch_example.1
  · rw [← hasValue_drop_iff repeated 6, tail, six]
    exact mismatch_example.2.1
  · rw [follow_step repeated 6, six, show repeated 6 = false by decide]
    norm_num
  · exact fun _ le => (residue_iff le).mpr (by unfold Residue; decide)

end Bernstein
end ConjectureLab.Collatz
