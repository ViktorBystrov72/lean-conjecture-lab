module

public import ConjectureLab.CollatzRealCoding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Real sections of binary cylinders

A residue of the 2-adic Bernstein value prescribes the initial parity
word. Compute the open ray of attainable real values for that prefix.
For a positive integer, the intersection over all precisions is either
empty or a closed ray whose endpoint is attained by its itinerary.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Bernstein

theorem residue_iff_prefix (w : Word) (n m : ℕ) :
    Residue w m n m ↔ ∀ i < m, w i = itinerary n i := by
  constructor
  · intro h
    have valid (k : ℕ) (le : k ≤ m) : Residue w k n k :=
      (residue_iff le).mp (dvd_trans (Nat.pow_dvd_pow 2 le) h)
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro lt
      obtain ⟨a, b⟩ := prefix_eq (u := w) (v := itinerary n) (k := i)
        (fun j ji => ih j ji (lt_trans ji lt))
      have state : num w n i = 2 ^ i * orbit shortcut i n := by
        rw [← num_itinerary, num, num, a, b]
      have d := valid (i+1) lt
      unfold Residue at d
      rw [num_step, state, pow_succ, mul_left_comm, mul_comm (w i).toNat, ← mul_add] at d
      exact branch_forced _ _ (Nat.dvd_of_mul_dvd_mul_left (by positivity) d)
  · intro same
    obtain ⟨a, b⟩ := prefix_eq same
    have eq : num w n m = num (itinerary n) n m := by rw [num, num, a, b]
    rw [Residue, eq, num_itinerary]
    exact dvd_mul_right _ _

theorem itinerary_injective : Function.Injective itinerary := by
  intro n r eq
  let k := n+r+1
  have large : n+r+1 < 2 ^ k := Nat.lt_pow_self (by decide)
  have a := (represents_iff _ n).mpr rfl k
  have b := (represents_iff _ r).mpr rfl k
  rw [eq] at a
  have same := same_residue a b
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt (show n < 2 ^ k by omega),
    Nat.mod_eq_of_lt (show r < 2 ^ k by omega)] using same

theorem drop_itinerary (n k : ℕ) :
    drop k (itinerary n) = itinerary (orbit shortcut k n) := by
  funext t
  simp only [drop, itinerary, shortcut_orbit_add]

theorem itinerary_aperiodic (n : ℕ) : Aperiodic (itinerary n) ↔ InjectiveOrbit n := by
  constructor
  · intro aper i j eq
    have sep (i j : ℕ) (lt : i < j) (same : orbit shortcut i n = orbit shortcut j n) :
        False := by
      apply aper i j lt
      rw [drop_itinerary, drop_itinerary, same]
    exact le_antisymm (le_of_not_gt (fun lt => sep j i lt eq.symm))
      (le_of_not_gt (fun lt => sep i j lt eq))
  · intro inj i j lt eq
    rw [drop_itinerary, drop_itinerary] at eq
    exact lt.ne (inj (itinerary_injective eq))

theorem follow_itinerary (n k : ℕ) (x : ℝ) :
    follow (itinerary n) k x = orbit shortcut k n +
      (3 : ℝ) ^ oddSteps k n / 2 ^ k * (x - n) := by
  have h := num_itinerary n k
  rw [num, ones_itinerary] at h
  have eq : (3 : ℝ) ^ oddSteps k n * n + offset (itinerary n) k =
      2 ^ k * (orbit shortcut k n : ℝ) := by exact_mod_cast h
  rw [follow, ones_itinerary]
  field_simp
  linarith

/-- Match the finite binary precision k of the natural number n, while
also realizing the exact real value x by an aperiodic word. -/
def Attainable (n k : ℕ) (x : ℝ) : Prop :=
  ∃ w : Word, Aperiodic w ∧ HasValue w x ∧ Residue w k n k

/-- The real section is an open ray with a computable rational endpoint. -/
theorem attainable_iff (n k : ℕ) (x : ℝ) :
    Attainable n k x ↔ x < (n : ℝ) - adjusted k n := by
  unfold Attainable
  simp only [residue_iff_prefix]
  rw [aperiodic_prefix_iff, follow_itinerary, adjusted]
  field_simp
  constructor <;> intro h <;> linarith

theorem adjusted_upper (n k : ℕ) : adjusted k n ≤ n + (2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [adjusted_step, pow_succ]
    split
    · have correction : adjusted k n * (1 / ((orbit shortcut k n : ℝ) + 1)) ≤ 2 ^ k := by
        rw [adjusted]
        field_simp
        exact one_le_pow₀ (by norm_num)
      linarith
    · linarith [show 0 < (2 : ℝ) ^ k by positivity]

/-- All residue classes can be attained at the same real value once
it lies strictly below -2^k. The all-zero prefix makes this sharp. -/
theorem all_residues_iff (k : ℕ) (x : ℝ) :
    (∀ n : ℕ, Attainable n k x) ↔ x < -(2 : ℝ) ^ k := by
  constructor
  · intro all
    have zero (i : ℕ) : orbit shortcut i 0 = 0 ∧ oddSteps i 0 = 0 := by
      induction i with
      | zero => exact ⟨rfl, rfl⟩
      | succ i ih => exact ih
    have strict := (attainable_iff _ _ _).mp (all 0)
    simpa [adjusted, (zero k).1, (zero k).2] using strict
  · intro h n
    exact (attainable_iff _ _ _).mpr (by linarith [adjusted_upper n k])

theorem endpoint_lt_partial (n k : ℕ) :
    (n : ℝ) - adjusted k n < value (itinerary n) k := by
  rw [sub_lt_comm, itinerary_identity, adjusted]
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)) (by positivity)

/-- At every finite precision a different word may be chosen. This
allows all values below the true limit, including the limit itself. -/
theorem all_precisions_iff {n : ℕ} (pos : 0 < n) (x : ℝ) :
    (∀ k : ℕ, Attainable n k x) ↔ ∃ z : ℝ, HasValue (itinerary n) z ∧ x ≤ z := by
  have rep := (represents_iff _ n).mpr rfl
  constructor
  · intro all
    have bound (k : ℕ) := (attainable_iff n k x).mp (all k)
    have inj := (injectiveOrbit_iff_adjusted pos).mpr
      ⟨(n : ℝ) - x, fun k => by linarith [bound k]⟩
    obtain ⟨z, lim⟩ := (rep.converges_iff pos).mpr inj
    exact ⟨z, lim, ge_of_tendsto' lim
      (fun k => (bound k).le.trans (endpoint_lt_partial n k).le)⟩
  · rintro ⟨z, lim, le⟩ k
    have ap := (itinerary_aperiodic n).mpr ((rep.converges_iff pos).mp ⟨z, lim⟩)
    have h : Attainable n k z := ⟨itinerary n, ap, lim, rep k⟩
    exact (attainable_iff _ _ _).mpr (le.trans_lt ((attainable_iff _ _ _).mp h))

/-- A strict inequality between the two real targets makes the
quantifier switch impossible on a hypothetical escaping orbit. -/
theorem finite_but_not_joint {n : ℕ} (pos : 0 < n) {x z : ℝ}
    (limit : HasValue (itinerary n) z) (lt : x < z) :
    (∀ k : ℕ, Attainable n k x) ∧
      ¬∃ w : Word, HasValue w x ∧ Represents w n := by
  refine ⟨(all_precisions_iff pos x).mpr ⟨z, limit, lt.le⟩, ?_⟩
  rintro ⟨w, conv, rep⟩
  rw [(represents_iff _ _).mp rep] at conv
  exact lt.ne (tendsto_nhds_unique conv limit)

/-- For each prescribed target a finite precision can exclude the
positive integer if and only if no positive orbit escapes. -/
theorem noEscape_iff_finite_exclusion :
    NoEscape ↔ ∀ n : ℕ, 0 < n → ∀ x : ℝ, ∃ k : ℕ, ¬Attainable n k x := by
  constructor
  · intro no n pos x
    by_contra! all
    obtain ⟨z, conv, _⟩ := (all_precisions_iff pos x).mp all
    exact noEscape_iff_no_integral_limit.mp no _ n pos
      ((represents_iff _ _).mpr rfl) ⟨z, conv⟩
  · intro exclusion n pos inj
    have rep := (represents_iff _ n).mpr rfl
    obtain ⟨z, conv⟩ := (rep.converges_iff pos).mpr inj
    obtain ⟨k, h⟩ := exclusion n pos z
    exact h ⟨_, (itinerary_aperiodic n).mpr inj, conv, rep k⟩

/-- An unconditional failure of exchanging the word and precision
quantifiers, with any given aperiodic word of finite real value as
the binary target. The natural-number case above is conditional. -/
theorem change_real_limit {u : Word} {x z : ℝ} (aper : Aperiodic u) (conv : HasValue u z)
    (lt : x < z) :
    (∀ k : ℕ, ∃ w : Word, Aperiodic w ∧ HasValue w x ∧ ∀ i < k, w i = u i) ∧
      ¬∃ w : Word, HasValue w x ∧ ∀ k : ℕ, ∀ i < k, w i = u i := by
  constructor
  · intro k
    rw [aperiodic_prefix_iff]
    apply lt_trans _ ((aper.drop k).below (conv.tail k))
    unfold follow
    exact div_lt_div_of_pos_right
      (add_lt_add_left (mul_lt_mul_of_pos_left lt (by positivity)) _) (by positivity)
  · rintro ⟨w, lim, same⟩
    have eq : w = u := funext fun i => same (i+1) i (by omega)
    rw [eq] at lim
    exact lt.ne (tendsto_nhds_unique lim conv)

end Bernstein
end ConjectureLab.Collatz
