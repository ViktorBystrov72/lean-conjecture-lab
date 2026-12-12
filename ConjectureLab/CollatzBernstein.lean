module

public import ConjectureLab.CollatzEscape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Binary words and the two limits of Bernstein's series

Each word defines compatible residues of the rational partial sums
at every power of two. A *single* natural number representing all
these residues forces the word to be its actual shortcut itinerary.
For positive starts, convergence in the reals then detects escape.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Bernstein
open Filter Finset

abbrev Word := ℕ → Bool

/-- The number of ones before position t. -/
def ones (w : Word) : ℕ → ℕ
  | 0 => 0
  | t+1 => ones w t + (w t).toNat

/-- The affine offset after clearing the power of two. -/
def offset (w : Word) : ℕ → ℕ
  | 0 => 0
  | t+1 => 3 ^ (w t).toNat * offset w t + (w t).toNat * 2 ^ t

/-- Numerator with the starting value included. -/
def num (w : Word) (n t : ℕ) : ℕ := 3 ^ ones w t * n + offset w t

@[simp] theorem num_zero (w : Word) (n : ℕ) : num w n 0 = n := by
  simp [num, ones, offset]

theorem num_step (w : Word) (n t : ℕ) :
    num w n (t+1) = 3 ^ (w t).toNat * num w n t + (w t).toNat * 2 ^ t := by
  simp only [num, ones, offset, pow_add]
  ring

/-- A residue r represents the partial sum modulo 2^m if
2^m divides 3^(ones w t) * r + offset w t. -/
def Residue (w : Word) (m r t : ℕ) : Prop := 2 ^ m ∣ num w r t

/-- The quantifier over the start is *outside* the one over lengths. -/
def Represents (w : Word) (n : ℕ) : Prop := ∀ t : ℕ, Residue w t n t

/-- Ordinary parity word of a natural number. -/
def itinerary (n : ℕ) : Word := fun t => decide (orbit shortcut t n % 2 ≠ 0)

theorem residue_iff {w : Word} {m r t : ℕ} (le : m ≤ t) :
    Residue w m r t ↔ Residue w m r m := by
  induction le with
  | refl => exact Iff.rfl
  | @step t le ih =>
    unfold Residue at *
    rw [num_step, Nat.dvd_add_left (dvd_mul_of_dvd_right
      (Nat.pow_dvd_pow 2 le) _)]
    have cop : Nat.Coprime (2 ^ m) (3 ^ (w t).toNat) :=
      ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
    exact Iff.trans ⟨fun d => cop.dvd_of_dvd_mul_left d,
      fun d => dvd_mul_of_dvd_right d _⟩ ih

theorem same_residue {w : Word} {m r s t : ℕ}
    (a : Residue w m r t) (b : Residue w m s t) : r ≡ s [MOD 2 ^ m] := by
  have eq := (Nat.modEq_zero_iff_dvd.mpr a).trans (Nat.modEq_zero_iff_dvd.mpr b).symm
  have cop : Nat.Coprime (2 ^ m) (3 ^ ones w t) :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  exact Nat.ModEq.cancel_left_of_coprime cop
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl (offset w t)) eq)

/-- Stabilization in the inverse limit holds for every word, with
no hypothesis about convergence of the partial sums in the reals. -/
theorem stable_residues (w : Word) (m : ℕ) :
    ∃! r : ℕ, r < 2 ^ m ∧ ∀ t ≥ m, Residue w m r t := by
  obtain ⟨_, _, dvd, ⟨q, rfl⟩⟩ := odd_run_residue m (ones w m)
  let b := q * offset w m
  let r := b % 2 ^ m
  have lt : r < 2 ^ m := Nat.mod_lt _ (by positivity)
  have rb : r ≡ b [MOD 2 ^ m] := Nat.mod_modEq _ _
  have base : Residue w m r m := by
    apply (((rb.mul_left (3 ^ ones w m)).add (Nat.ModEq.refl (offset w m))).dvd_iff
      dvd_rfl).mpr
    simpa only [b, add_mul, one_mul, mul_assoc] using
      dvd_mul_of_dvd_left dvd (offset w m)
  refine ⟨r, ⟨lt, fun _ le => (residue_iff le).mpr base⟩, ?_⟩
  rintro s ⟨small, good⟩
  have same := same_residue (good m le_rfl) base
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt lt] using same

theorem compatible_residues {w : Word} {m M r R : ℕ} (le : m ≤ M)
    (a : Residue w m r m) (b : Residue w M R M) : R ≡ r [MOD 2 ^ m] :=
  same_residue (w := w) (t := M) (dvd_trans (Nat.pow_dvd_pow 2 le) b)
    ((residue_iff le).mpr a)

theorem num_itinerary (n t : ℕ) : num (itinerary n) n t = 2 ^ t * orbit shortcut t n := by
  induction t with
  | zero => simp [orbit]
  | succ t ih =>
    rw [num_step, ih, shortcut_orbit_add t 1, pow_succ]
    have local_step (y : ℕ) :
        3 ^ (decide (y % 2 ≠ 0)).toNat * y + (decide (y % 2 ≠ 0)).toNat =
          2 * shortcut y := by
      by_cases even : y % 2 = 0 <;> simp [even, shortcut] <;> omega
    change 3 ^ _ * _ + _ * _ = 2 ^ t * 2 * shortcut (orbit shortcut t n)
    rw [mul_assoc (2 ^ t), ← local_step]
    unfold itinerary
    ring

theorem ones_itinerary (n t : ℕ) : ones (itinerary n) t = oddSteps t n := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [ones, ih, oddSteps_add]
    by_cases even : orbit shortcut t n % 2 = 0 <;> simp [oddSteps, itinerary, even]

/-- A prefix cannot take the wrong branch and still give an integer. -/
theorem branch_forced (b : Bool) (y : ℕ)
    (d : 2 ∣ 3 ^ b.toNat * y + b.toNat) : b = decide (y % 2 ≠ 0) := by
  cases b <;> simp at * <;> omega

theorem represents_iff (w : Word) (n : ℕ) : Represents w n ↔ w = itinerary n := by
  constructor
  · intro rep
    have bit (j : ℕ) (h : num w n j = 2 ^ j * orbit shortcut j n) :
        w j = itinerary n j := by
      apply branch_forced (w j) (orbit shortcut j n)
      have d := rep (j+1)
      unfold Residue at d
      rw [num_step, h, pow_succ, mul_left_comm, mul_comm (w j).toNat, ← mul_add] at d
      exact Nat.dvd_of_mul_dvd_mul_left (by positivity) d
    have state (t : ℕ) : num w n t = 2 ^ t * orbit shortcut t n := by
      induction t with
      | zero => simp [orbit]
      | succ t ih =>
        rw [num_step, ih, bit t ih, ← num_itinerary n (t+1), num_step, num_itinerary]
    exact funext fun t => bit t (state t)
  · rintro rfl t
    unfold Residue
    rw [num_itinerary]
    exact dvd_mul_right _ _

/-- Real partial sums of the same rational sequence. -/
noncomputable def value (w : Word) (t : ℕ) : ℝ :=
  -(offset w t : ℝ) / 3 ^ ones w t

def HasValue (w : Word) (x : ℝ) : Prop :=
  Tendsto (value w) atTop (nhds x)

theorem value_step (w : Word) (t : ℕ) :
    value w (t+1) = value w t - (w t).toNat * (2 : ℝ) ^ t / 3 ^ ones w (t+1) := by
  simp only [value, ones, offset, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    pow_add]
  field_simp
  ring

theorem value_eq_sum (w : Word) (t : ℕ) :
    value w t = -∑ i ∈ range t, (w i).toNat * (2 : ℝ) ^ i / 3 ^ ones w (i+1) := by
  induction t with
  | zero => simp [value, offset]
  | succ t ih => rw [sum_range_succ, value_step, ih]; ring

theorem antitone_value (w : Word) : Antitone (value w) := by
  apply antitone_nat_of_succ_le
  intro i
  rw [value_step]
  exact sub_le_self _ (by positivity)

theorem hasValue_iff_bddBelow (w : Word) :
    (∃ x, HasValue w x) ↔ BddBelow (Set.range (value w)) := by
  constructor
  · rintro ⟨x, limit⟩
    refine ⟨x, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (antitone_value w).le_of_tendsto limit t
  · exact fun h => ⟨_, tendsto_atTop_ciInf (antitone_value w) h⟩

/-- Delete the first k decisions. -/
def drop (k : ℕ) (w : Word) : Word := fun i => w (k+i)

/-- No two distinct tails agree, i.e., no eventual periodicity. -/
def Aperiodic (w : Word) : Prop := ∀ i j : ℕ, i < j → drop i w ≠ drop j w

theorem drop_add (w : Word) (k t : ℕ) :
    drop t (drop k w) = drop (k+t) w := by
  funext i
  simp only [drop, Nat.add_assoc]

theorem aperiodic_of_drop {w : Word} {k : ℕ} (h : Aperiodic (drop k w)) :
    Aperiodic w := by
  intro i j lt same
  apply h i j lt
  rw [drop_add, drop_add, Nat.add_comm k i, Nat.add_comm k j, ← drop_add, ← drop_add, same]

theorem ones_add (w : Word) (k t : ℕ) :
    ones w (k+t) = ones w k + ones (drop k w) t := by
  induction t with
  | zero => simp [ones]
  | succ t ih => rw [← Nat.add_assoc, ones, ih, ones, Nat.add_assoc]; rfl

theorem offset_add (w : Word) (k t : ℕ) :
    offset w (k+t) = 3 ^ ones (drop k w) t * offset w k + 2 ^ k * offset (drop k w) t := by
  induction t with
  | zero => simp [ones, offset]
  | succ t ih =>
    rw [← Nat.add_assoc, offset, ih, ones, offset, pow_add, pow_add]
    change _ = 3 ^ _ * 3 ^ (w (k+t)).toNat * _ +
      2 ^ k * (3 ^ (w (k+t)).toNat * _ + (w (k+t)).toNat * _)
    ring

/-- Real branch composition. Its decisions are supplied by w, with
no assumption that they follow the parity of the current real input. -/
noncomputable def follow (w : Word) (k : ℕ) (x : ℝ) : ℝ :=
  (3 ^ ones w k * x + offset w k) / 2 ^ k

theorem follow_step (w : Word) (k : ℕ) (x : ℝ) :
    follow w (k+1) x = (3 ^ (w k).toNat * follow w k x + (w k).toNat) / 2 := by
  simp only [follow, ones, offset, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    pow_add, pow_one]
  field_simp
  ring

theorem value_drop (w : Word) (k t : ℕ) :
    value (drop k w) t = follow w k (value w (t+k)) := by
  rw [Nat.add_comm t k]
  simp only [value, follow, ones_add, offset_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, pow_add]
  field_simp
  ring

theorem hasValue_drop_iff (w : Word) (k : ℕ) (x : ℝ) :
    HasValue (drop k w) (follow w k x) ↔ HasValue w x := by
  unfold HasValue
  rw [← tendsto_add_atTop_iff_nat k (f := value w)]
  have eq : value (drop k w) = fun t => follow w k (value w (t+k)) :=
    funext (value_drop w k)
  rw [eq]
  constructor
  · intro h
    let inv (z : ℝ) := (2 ^ k * z - offset w k) / 3 ^ ones w k
    have left (z : ℝ) : inv (follow w k z) = z := by
      unfold inv follow
      field_simp
      ring
    have lim : Tendsto (fun t => inv (follow w k (value w (t+k)))) atTop
        (nhds (inv (follow w k x))) :=
      ((tendsto_const_nhds.mul h).sub_const _).div_const _
    simpa only [left] using lim
  · intro h
    exact ((tendsto_const_nhds.mul h).add_const _).div_const _

theorem HasValue.tail {w : Word} {x : ℝ} (h : HasValue w x) (k : ℕ) :
    HasValue (drop k w) (follow w k x) := (hasValue_drop_iff w k x).mpr h

theorem itinerary_identity (n t : ℕ) :
    (n : ℝ) - value (itinerary n) t =
      2 ^ t * (orbit shortcut t n : ℝ) / 3 ^ oddSteps t n := by
  have eq := num_itinerary n t
  rw [num, ones_itinerary] at eq
  have cast : (3 : ℝ) ^ oddSteps t n * n + offset (itinerary n) t =
      2 ^ t * (orbit shortcut t n : ℝ) := by exact_mod_cast eq
  rw [value, ones_itinerary, ← cast]
  field_simp
  ring

theorem itinerary_bounds {n : ℕ} (pos : 0 < n) (t : ℕ) :
    (n : ℝ) - value (itinerary n) t ≤ adjusted t n ∧
    adjusted t n ≤ 2 * ((n : ℝ) - value (itinerary n) t) := by
  have one : (1 : ℝ) ≤ orbit shortcut t n := by
    exact_mod_cast (show 1 ≤ orbit shortcut t n from shortcut_positive pos t)
  rw [itinerary_identity, adjusted, ← mul_div_assoc, mul_left_comm 2]
  constructor <;> apply div_le_div_of_nonneg_right _ (by positivity) <;>
    apply mul_le_mul_of_nonneg_left _ (by positivity) <;> linarith

/-- For a fixed positive integral 2-adic value the real series converges
exactly when the positive orbit escapes every bounded set. -/
theorem Represents.converges_iff {w : Word} {n : ℕ} (rep : Represents w n) (pos : 0 < n) :
    (∃ x : ℝ, HasValue w x) ↔ InjectiveOrbit n := by
  rw [(represents_iff w n).mp rep, hasValue_iff_bddBelow, injectiveOrbit_iff_adjusted pos]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨2 * ((n : ℝ) - b), fun t => ?_⟩
    have low : b ≤ value (itinerary n) t := hb ⟨t, rfl⟩
    linarith [(itinerary_bounds pos t).2]
  · rintro ⟨B, bound⟩
    refine ⟨(n : ℝ) - B, ?_⟩
    rintro _ ⟨t, rfl⟩
    linarith [(itinerary_bounds pos t).1, bound t]

/-- The precise simultaneous-limit obstruction. -/
theorem noEscape_iff_no_integral_limit :
    NoEscape ↔ ∀ (w : Word) (n : ℕ), 0 < n → Represents w n → ¬∃ x : ℝ, HasValue w x := by
  constructor
  · exact fun h _ n pos rep conv => h n pos ((rep.converges_iff pos).mp conv)
  · intro h n pos inj
    have rep := (represents_iff (itinerary n) n).mpr rfl
    exact h _ n pos rep ((rep.converges_iff pos).mpr inj)

/-- Equivalent formulation using only integer comparisons of finite sums. -/
theorem noEscape_iff_offset :
    NoEscape ↔ ∀ (w : Word) (n : ℕ), 0 < n → Represents w n →
      ∀ M : ℕ, ∃ t : ℕ, M * 3 ^ ones w t < offset w t := by
  rw [noEscape_iff_no_integral_limit]
  have step (w : Word) (t M : ℕ) :
      M * 3 ^ ones w t < offset w t ↔ value w t < -(M : ℝ) := by
    rw [value, div_lt_iff₀ (by positivity), neg_mul, neg_lt_neg_iff]
    exact_mod_cast Iff.rfl
  constructor
  · intro h w n pos rep M
    by_contra! bound
    apply h w n pos rep
    rw [hasValue_iff_bddBelow]
    refine ⟨-(M : ℝ), ?_⟩
    rintro _ ⟨t, rfl⟩
    exact not_lt.mp (fun lt => not_lt_of_ge (bound t) ((step w t M).mpr lt))
  · intro h w n pos rep conv
    obtain ⟨b, hb⟩ := (hasValue_iff_bddBelow w).mp conv
    obtain ⟨M, hM⟩ := exists_nat_gt (-b)
    obtain ⟨t, ht⟩ := h w n pos rep M
    have low : b ≤ value w t := hb ⟨t, rfl⟩
    linarith [(step w t M).mp ht]

end Bernstein
end ConjectureLab.Collatz
