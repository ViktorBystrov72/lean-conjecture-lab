module

public import ConjectureLab.CollatzCommonLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Real values of aperiodic binary words

The range of the real Bernstein map on aperiodic words where the
series converges is exactly the open ray below -1. For surjectivity
we control the real branch orbit and force one state outside the
rationals of odd denominator.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Bernstein
open Filter

theorem Aperiodic.occurs {w : Word} (aper : Aperiodic w) (b : Bool) (N : ℕ) :
    ∃ i ≥ N, w i = b := by
  by_contra! missed
  apply aper N (N+1) (by omega)
  funext i
  have a := missed (N+i) (by omega)
  have c := missed (N+1+i) (by omega)
  unfold drop
  cases b <;> simp_all

theorem follow_nondec {w : Word} {x : ℝ} {i j : ℕ}
    (conv : HasValue w x) (le : i ≤ j) (base : -1 ≤ follow w i x) : follow w i x ≤ follow w j x := by
  induction le with
  | refl => exact le_rfl
  | @step k _ ih =>
    have := (conv.tail k).nonpos
    rw [follow_step]
    cases w k <;> norm_num <;> linarith

theorem Aperiodic.below {w : Word} {x : ℝ} (aper : Aperiodic w) (conv : HasValue w x) :
    x < -1 := by
  by_contra! low
  have init : -1 ≤ follow w 0 x := by simpa [follow, ones, offset] using low
  obtain ⟨i, _, zero⟩ := aper.occurs false 0
  have at_i := init.trans (follow_nondec conv (Nat.zero_le i) init)
  have half : -(1/2 : ℝ) ≤ follow w (i+1) x := by
    rw [follow_step, zero]
    norm_num
    linarith
  obtain ⟨j, ij, one⟩ := aper.occurs true (i+1)
  have at_j := half.trans (follow_nondec conv ij (by linarith : -1 ≤ follow w (i+1) x))
  have quarter : -(1/4 : ℝ) ≤ follow w (j+1) x := by
    rw [follow_step, one]
    norm_num
    linarith
  obtain ⟨k, jk, one'⟩ := aper.occurs true (j+1)
  have at_k := quarter.trans (follow_nondec conv jk (by linarith : -1 ≤ follow w (j+1) x))
  have upper := (conv.tail (k+1)).nonpos
  rw [follow_step, one'] at upper
  norm_num at upper
  linarith

theorem remainder_eq (w : Word) (x : ℝ) (i : ℕ) :
    value w i - x = 2 ^ i / 3 ^ ones w i * (-follow w i x) := by
  unfold value follow
  field_simp
  ring

/-- A real orbit trapped in a bounded interval to the left of -1
must start at the real series value. This allows equality at -1. -/
theorem hasValue_of_trapped {w : Word} {x M : ℝ} (pos : 0 < M)
    (trap : ∀ t, 1 ≤ -follow w t x ∧ -follow w t x ≤ M) : HasValue w x := by
  have lower (t : ℕ) : x ≤ value w t := by
    rw [← sub_nonneg, remainder_eq]
    exact mul_nonneg (by positivity) (by linarith [(trap t).1])
  obtain ⟨z, limit⟩ := (hasValue_iff_bddBelow w).mpr
    ⟨x, by rintro _ ⟨t, rfl⟩; exact lower t⟩
  have conv : Tendsto (value w) atTop (nhds z) := limit
  have le : x ≤ z := ge_of_tendsto' conv lower
  obtain eq | lt := le.eq_or_lt
  · exact eq.symm ▸ limit
  have gap : 0 < (z-x) / (3*M) := by positivity
  obtain ⟨N, close⟩ := eventually_atTop.1 (conv.eventually
    (gt_mem_nhds (show z < z + (z-x) / (3*M) by linarith)))
  have zeros (i : ℕ) (hi : N ≤ i) : w i = false := by
    by_contra! h
    have one : w i = true := by simpa using h
    have drop_eq : value w i - value w (i+1) =
        (2 : ℝ) ^ i / 3 ^ ones w i / 3 := by
      rw [value_step, sub_sub_cancel, ones, one]
      simp [pow_succ, div_div]
    have small : value w i - value w (i+1) < (z-x) / (3*M) := by
      have late : value w i < z + (z-x) / (3*M) := close i hi
      linarith [(antitone_value w).le_of_tendsto limit (i+1)]
    rw [drop_eq, lt_div_iff₀ (by positivity)] at small
    have big := mul_le_mul_of_nonneg_left (trap i).2
      (show 0 ≤ (2 : ℝ) ^ i / 3 ^ ones w i by positivity)
    rw [← remainder_eq] at big
    linarith [(antitone_value w).le_of_tendsto limit i]
  have decay (k : ℕ) : -follow w (N+k) x = -follow w N x / 2 ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, follow_step, zeros _ (by omega)]
      simp only [Bool.toNat_false, Nat.cast_zero, pow_zero, one_mul, add_zero, ← neg_div,
        ih, pow_succ, div_div]
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt M (show (1 : ℝ) < 2 by norm_num)
  have left := (trap (N+k)).1
  rw [decay, le_div_iff₀ (by positivity)] at left
  linarith [(trap N).2]

/-- Greedy real dynamics for the magnitude of a state. -/
noncomputable def magnitude (s : ℝ) : ℕ → ℝ
  | 0 => s
  | i+1 =>
    let r := magnitude s i
    if r ≤ 2 then (3*r-1)/2 else r/2

noncomputable def greedy (s : ℝ) : Word := fun i => decide (magnitude s i ≤ 2)

theorem magnitude_bounds {s : ℝ} (big : 1 < s) (i : ℕ) :
    1 < magnitude s i ∧ magnitude s i ≤ max s (5/2) := by
  induction i with
  | zero => exact ⟨big, le_max_left _ _⟩
  | succ i ih =>
    have := le_max_right s (5/2)
    rw [magnitude]
    split <;> constructor <;> linarith

theorem greedy_follow (s : ℝ) (i : ℕ) :
    -follow (greedy s) i (-s) = magnitude s i := by
  induction i with
  | zero => simp [magnitude, follow, ones, offset]
  | succ i ih =>
    rw [follow_step, magnitude]
    by_cases le : magnitude s i ≤ 2 <;> simp [greedy, le] <;> linarith

theorem greedy_value {s : ℝ} (big : 1 < s) : HasValue (greedy s) (-s) := by
  apply hasValue_of_trapped (M := max s (5/2)) (by positivity)
  intro i
  rw [greedy_follow]
  exact ⟨(magnitude_bounds big i).1.le, (magnitude_bounds big i).2⟩

/-- Keep the first k digits of u and use v thereafter. -/
def join (k : ℕ) (u v : Word) : Word := fun i =>
  if i < k then u i else v (i-k)

theorem drop_join (u v : Word) (k : ℕ) : drop k (join k u v) = v := by
  funext i
  simp [drop, join]

theorem follow_prefix {u v : Word} {k : ℕ}
    (same : ∀ r < k, u r = v r) (x : ℝ) : follow u k x = follow v k x := by
  obtain ⟨a, b⟩ := prefix_eq same
  rw [follow, follow, a, b]

theorem join_value {u v : Word} {k : ℕ} {x : ℝ} (h : HasValue v (follow u k x)) :
    HasValue (join k u v) x := by
  rw [← hasValue_drop_iff _ k, drop_join,
    follow_prefix (u := join k u v) (v := u) (fun i hi => by simp [join, hi])]
  exact h

theorem aperiodic_join {u v : Word} {k : ℕ} (aper : Aperiodic v) :
    Aperiodic (join k u v) := by
  apply aperiodic_of_drop (k := k)
  rwa [drop_join]

theorem coding_of_nonOddDen {x : ℝ} (low : x < -1) (outside : ¬OddDen x) :
    ∃ w : Word, Aperiodic w ∧ HasValue w x := by
  have conv : HasValue (greedy (-x)) x := by
    simpa using greedy_value (show 1 < -x by linarith)
  refine ⟨_, ?_, conv⟩
  by_contra periodic
  apply outside
  simpa [follow, ones, offset] using oddDen_of_periodic conv periodic 0

theorem coding_below_two {x : ℝ} (low : x < -2) :
    ∃ w : Word, Aperiodic w ∧ HasValue w x := by
  by_cases even : OddDen (x / 2)
  · obtain ⟨v, aper, conv⟩ := coding_of_nonOddDen
      (show (3*x+1)/2 < -1 by linarith) (incompatible_branches even)
    refine ⟨join 1 (fun _ => true) v, aperiodic_join aper, join_value ?_⟩
    simpa [follow, ones, offset] using conv
  · obtain ⟨v, aper, conv⟩ := coding_of_nonOddDen (show x/2 < -1 by linarith) even
    refine ⟨join 1 (fun _ => false) v, aperiodic_join aper, join_value ?_⟩
    simpa [follow, ones, offset] using conv

theorem follow_constant_one (x : ℝ) (t : ℕ) :
    follow (fun _ => true) t x + 1 = (3/2 : ℝ) ^ t * (x+1) := by
  induction t with
  | zero => simp [follow, ones, offset]
  | succ t ih =>
    rw [follow_step, pow_succ]
    simp only [Bool.toNat_true, pow_one, Nat.cast_one]
    linarith

/-- Exact range for aperiodic words. A finite prefix of ones makes
both decisions available. Choose one with a non-odd-denominator
successor, then use the bounded real dynamics. -/
theorem aperiodic_range (x : ℝ) :
    (∃ w : Word, Aperiodic w ∧ HasValue w x) ↔ x < -1 := by
  constructor
  · rintro ⟨_, aper, conv⟩
    exact aper.below conv
  · intro low
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / (-(x+1)))
      (show 1 < (3/2 : ℝ) by norm_num)
    rw [div_lt_iff₀ (by linarith : 0 < -(x+1))] at hk
    have below : follow (fun _ => true) k x < -2 := by
      linarith [follow_constant_one x k]
    obtain ⟨v, aper, conv⟩ := coding_below_two below
    exact ⟨_, aperiodic_join aper, join_value conv⟩

theorem Aperiodic.drop {w : Word} (aper : Aperiodic w) (k : ℕ) :
    Aperiodic (Bernstein.drop k w) := by
  intro i j lt
  rw [drop_add, drop_add]
  exact aper _ _ (by omega)

/-- The attainable real values in a fixed finite cylinder. -/
theorem aperiodic_prefix_iff (u : Word) (k : ℕ) (x : ℝ) :
    (∃ w : Word, Aperiodic w ∧ HasValue w x ∧ ∀ r < k, w r = u r) ↔
      follow u k x < -1 := by
  constructor
  · rintro ⟨w, aper, conv, same⟩
    rw [← follow_prefix same]
    exact (aper.drop k).below (conv.tail k)
  · intro h
    obtain ⟨v, aper, conv⟩ := (aperiodic_range _).mpr h
    exact ⟨_, aperiodic_join aper, join_value conv, fun i hi => by simp [join, hi]⟩

end Bernstein
end ConjectureLab.Collatz
