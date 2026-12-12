module

public import ConjectureLab.CollatzPotentials
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A Green function test for the shortcut map

On a path of finite length the residual telescopes. A repeated endpoint
allows exact cancellation of the terminal atom. In the other direction,
the survival function obstructs even a one-sided, integrable test.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Dual
open Finset

noncomputable def atom (n v : ℕ) : ℝ := if v = n then 1 else 0

noncomputable def slopeSq (n t : ℕ) : ℝ :=
  ((3 : ℝ) ^ oddSteps t n / 2 ^ t) ^ 2

theorem slopeSq_pos (n t : ℕ) : 0 < slopeSq n t := by
  unfold slopeSq
  positivity

theorem slopeSq_add (n i k : ℕ) :
    slopeSq n (i+k) = slopeSq n i * slopeSq (orbit shortcut i n) k := by
  simp only [slopeSq, oddSteps_add, pow_add]
  ring

theorem slopeSq_lt {n k : ℕ} (pos : 0 < n) (long : 0 < k)
    (loop : orbit shortcut k n = n) : slopeSq n k < 1 := by
  apply pow_lt_one₀ (by positivity) _ (by decide)
  apply (div_lt_one (by positivity)).mpr
  exact_mod_cast cycle_strict_slope pos long loop

theorem residual_linear (b c : ℕ → ℝ) (z : ℝ) (v : ℕ) :
    residual (fun x => b x + z * c x) v = residual b v + z * residual c v := by
  unfold residual oddTerm
  split <;> ring

theorem residual_atom (n v : ℕ) :
    residual (atom n) v = 4 * (atom n v - slopeSq n 1 * atom (shortcut n) v) := by
  unfold residual oddTerm atom slopeSq
  simp only [oddSteps, shortcut, pow_one, zero_add]
  by_cases h : n % 2 = 0
  · have a : (2*v = n) ↔ v = n/2 := by omega
    have b : 2*(v/3)+1 ≠ n := by omega
    simp [h, a, b]
    split_ifs <;> ring
  · have a : 2*v ≠ n := by omega
    simp [h, a]
    split_ifs <;> first | omega | ring

/-- Sum only the first k visits, including the start for k > 0. -/
noncomputable def visits (n k v : ℕ) : ℝ :=
  ∑ t ∈ range k, slopeSq n t * atom (orbit shortcut t n) v

theorem residual_visits (n k v : ℕ) :
    residual (visits n k) v =
      4 * (atom n v - slopeSq n k * atom (orbit shortcut k n) v) := by
  induction k with
  | zero => simp [residual, oddTerm, visits, orbit, slopeSq, oddSteps]
  | succ k ih =>
    have add : visits n (k+1) = fun x =>
        visits n k x + slopeSq n k * atom (orbit shortcut k n) x := by
      funext x
      rw [visits, sum_range_succ, visits]
    rw [add, residual_linear, ih, residual_atom, slopeSq_add, shortcut_orbit_add]
    rw [show orbit shortcut 1 (orbit shortcut k n) = shortcut (orbit shortcut k n) by rfl]
    ring


/-- A prefix followed by the geometric sum of full laps. -/
noncomputable def green (n i k v : ℕ) : ℝ :=
  let y := orbit shortcut i n
  visits n i v + slopeSq n i / (1 - slopeSq y k) * visits y k v

theorem residual_green {n i k : ℕ} (pos : 0 < n) (long : 0 < k)
    (loop : orbit shortcut k (orbit shortcut i n) = orbit shortcut i n) (v : ℕ) :
    residual (green n i k) v = 4 * atom n v := by
  have ne := sub_ne_zero.mpr (slopeSq_lt (shortcut_positive pos i) long loop).ne'
  unfold green
  rw [residual_linear, residual_visits, residual_visits, loop]
  field_simp
  ring

theorem visits_vanish {n k v : ℕ} (away : ∀ t < k, orbit shortcut t n ≠ v) :
    visits n k v = 0 := by
  refine sum_eq_zero fun t ht => ?_
  simp [atom, (away t (mem_range.mp ht)).symm]

theorem green_finite (n i k : ℕ) :
    ∃ B : ℕ, ∀ v > B, green n i k v = 0 := by
  refine ⟨(range (i+k)).sup (fun t => orbit shortcut t n), fun v hv => ?_⟩
  have away (t : ℕ) (lt : t < i+k) : orbit shortcut t n ≠ v :=
    (lt_of_le_of_lt (le_sup (f := fun u => orbit shortcut u n) (mem_range.mpr lt)) hv).ne
  have pre := visits_vanish (n := n) (k := i) (v := v) fun t lt => away t (by omega)
  have lap := visits_vanish (n := orbit shortcut i n) (k := k) (v := v)
    fun t lt => by rw [← shortcut_orbit_add]; exact away _ (by omega)
  simp [green, pre, lap]

/-- The weighted space allows some unbounded tests. -/
def Admissible (b : ℕ → ℝ) : Prop := Summable fun n => midpoint n * |b n|

theorem bounded_admissible {b : ℕ → ℝ} {C : ℝ} (bound : ∀ n, |b n| ≤ C) :
    Admissible b := by
  apply Summable.of_nonneg_of_le (fun n => by unfold midpoint; positivity)
    _ (midpoint_summable.mul_right C)
  exact fun n => mul_le_mul_of_nonneg_left (bound n) (by unfold midpoint; positivity)

theorem finite_bounded {b : ℕ → ℝ} {B : ℕ} (fin : ∀ v > B, b v = 0) :
    ∃ C : ℝ, ∀ n, |b n| ≤ C := by
  refine ⟨∑ i ∈ range (B+1), |b i|, fun n => ?_⟩
  by_cases h : n ≤ B
  · exact single_le_sum (f := fun i => |b i|) (fun _ _ => abs_nonneg _)
      (mem_range.mpr (by omega))
  rw [fin n (by omega), abs_zero]
  exact sum_nonneg fun _ _ => abs_nonneg _

theorem Admissible.compare {b c : ℕ → ℝ} (h : Admissible b)
    (pos : ∀ n, 0 ≤ c n) (le : ∀ n, c n ≤ |b n|) :
    Summable fun n => shifted n * c n := by
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (by unfold shifted; positivity) (pos n))
    _ h
  exact fun n => mul_le_mul (shifted_lt n).le (le n) (pos n) (by unfold midpoint; positivity)

theorem Admissible.nonneg {b : ℕ → ℝ} (h : Admissible b)
    (sign : ∀ n, 0 ≤ residual b n) : ∀ n, 0 ≤ b n :=
  maximum_principle sign (h.compare (fun _ => le_max_right _ _)
    fun _ => max_le (neg_le_abs _) (abs_nonneg _))


theorem Admissible.sub {b c : ℕ → ℝ} (hb : Admissible b) (hc : Admissible c) :
    Admissible (fun n => b n - c n) := by
  unfold Admissible at *
  apply Summable.of_nonneg_of_le (fun n => by unfold midpoint; positivity) _ (hb.add hc)
  intro n
  simp only [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) (by unfold midpoint; positivity)

theorem Admissible.mono {b c : ℕ → ℝ} (hb : Admissible b) (hc : Admissible c)
    (le : ∀ n, residual b n ≤ residual c n) (v : ℕ) : b v ≤ c v := by
  apply sub_nonneg.mp
  apply (hc.sub hb).nonneg _ v
  intro n
  have eq := residual_linear c b (-1) n
  simp only [neg_one_mul, ← sub_eq_add_neg] at eq
  exact eq.ge.trans' (sub_nonneg.mpr (le _))

theorem Admissible.unique {b c : ℕ → ℝ} (hb : Admissible b) (hc : Admissible c)
    (eq : ∀ n, residual b n = residual c n) : b = c :=
  funext fun v => le_antisymm (hb.mono hc (fun n => (eq n).le) v)
    (hc.mono hb (fun n => (eq n).ge) v)

theorem survival_sq_le (n : ℕ) : survival n ^ 2 ≤ 4 * midpoint n := by
  apply le_trans (pow_le_pow_left₀ (survival_bounds n).1 (survival_bounds n).2 _)
  unfold midpoint
  field_simp
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- A single strict inequality excludes escape from that start. -/
theorem Admissible.repeats {b : ℕ → ℝ} (h : Admissible b)
    (sign : ∀ n, 0 ≤ residual b n) {m : ℕ} (pos : 0 < m)
    (strict : 0 < residual b m) : ¬InjectiveOrbit m := by
  have sum : Summable fun n => survival n ^ 2 * b n := by
    apply Summable.of_nonneg_of_le (fun n => mul_nonneg (sq_nonneg _) (h.nonneg sign n))
      _ (Summable.mul_left 4 h)
    intro n
    rw [← mul_assoc]
    exact mul_le_mul (survival_sq_le n) (le_abs_self _) (h.nonneg sign _)
      (by unfold midpoint; positivity)
  have eq := annihilated (survival_power 2) sum (fun _ => sq_nonneg _) sign m strict
  intro inj
  exact (pow_pos ((survival_positive_iff pos).mpr inj) 2).ne' eq

/-- The exact source equation. -/
def Source (m : ℕ) (b : ℕ → ℝ) : Prop := ∀ v, residual b v = 4 * atom m v

theorem Source.nonneg {m : ℕ} {b : ℕ → ℝ} (h : Source m b) (v : ℕ) :
    0 ≤ residual b v := by
  rw [h, atom]
  split <;> norm_num

theorem Source.strict {m : ℕ} {b : ℕ → ℝ} (h : Source m b) :
    0 < residual b m := by
  rw [h, atom, ite_eq_left rfl]
  norm_num

theorem repeats_iff_finite_source {m : ℕ} (pos : 0 < m) :
    ¬InjectiveOrbit m ↔ ∃ b : ℕ → ℝ, Source m b ∧ ∃ B : ℕ, ∀ v > B, b v = 0 := by
  constructor
  · intro rep
    obtain ⟨i, k, long, loop⟩ := (repeated_iff_cycle m).mp rep
    exact ⟨green m i k, residual_green pos long loop, green_finite m i k⟩
  · rintro ⟨b, eq, B, fin⟩
    obtain ⟨_, bound⟩ := finite_bounded fin
    exact (bounded_admissible bound).repeats eq.nonneg pos eq.strict

theorem repeats_iff_test {m : ℕ} (pos : 0 < m) :
    ¬InjectiveOrbit m ↔ ∃ b, Admissible b ∧ (∀ n, 0 ≤ residual b n) ∧
      0 < residual b m := by
  constructor
  · intro rep
    obtain ⟨b, eq, _, fin⟩ := (repeats_iff_finite_source pos).mp rep
    obtain ⟨_, bound⟩ := finite_bounded fin
    exact ⟨b, bounded_admissible bound, eq.nonneg, eq.strict⟩
  · rintro ⟨_, h, sign, strict⟩
    exact h.repeats sign pos strict


theorem Source.formula {n i k : ℕ} {b : ℕ → ℝ} (h : Source n b) (adm : Admissible b)
    (pos : 0 < n) (long : 0 < k)
    (loop : orbit shortcut k (orbit shortcut i n) = orbit shortcut i n) :
    b = green n i k := by
  obtain ⟨_, fin⟩ := green_finite n i k
  obtain ⟨_, bound⟩ := finite_bounded fin
  exact adm.unique (bounded_admissible bound) fun v =>
    (h v).trans (residual_green pos long loop v).symm

/-- The positive support of the unique admissible solution records
exactly which vertices occur, even before the first cycle. -/
theorem Source.support {n : ℕ} {b : ℕ → ℝ} (h : Source n b) (adm : Admissible b)
    (pos : 0 < n) (v : ℕ) :
    0 < b v ↔ ∃ t, orbit shortcut t n = v := by
  have nonneg := adm.nonneg h.nonneg
  constructor
  · intro lt
    by_contra! away
    obtain ⟨i, k, long, loop⟩ := (repeated_iff_cycle n).mp (adm.repeats h.nonneg pos h.strict)
    have pre := visits_vanish (n := n) (k := i) (v := v) fun t _ => away t
    have lap := visits_vanish (n := orbit shortcut i n) (k := k) (v := v)
      fun t _ => by rw [← shortcut_orbit_add]; exact away _
    rw [h.formula adm pos long loop] at lt
    simp [green, pre, lap] at lt
  · rintro ⟨t, rfl⟩
    have extra : 0 ≤ oddTerm b n := by
      rw [oddTerm]
      split
      · exact mul_nonneg (by norm_num) (nonneg _)
      · exact le_rfl
    have strict := h.strict
    unfold residual at strict
    have start : 0 < b n := by linarith [nonneg (2*n)]
    have lt := lt_of_lt_of_le start (prefix_bound nonneg h.nonneg n t)
    exact pos_of_mul_pos_right lt (by positivity)

theorem Source.at_one {n t : ℕ} {b : ℕ → ℝ} (h : Source n b) (adm : Admissible b)
    (pos : 0 < n) (first : ∀ j < t, orbit shortcut j n ≠ 1)
    (hit : orbit shortcut t n = 1) : b 1 = 16 / 7 * slopeSq n t := by
  have loop : orbit shortcut 2 (orbit shortcut t n) = orbit shortcut t n := by
    rw [hit]
    decide +kernel
  have tail : visits 1 2 1 = 1 := by
    norm_num [visits, sum_range_succ, atom, slopeSq, oddSteps, orbit, shortcut]
  have slope : slopeSq 1 2 = 9/16 := by norm_num [slopeSq, oddSteps, shortcut]
  rw [h.formula adm pos (by decide : 0 < 2) loop]
  simp only [green, visits_vanish first, hit, tail, slope]
  ring

theorem reachesOne_iff_source {n : ℕ} (pos : 0 < n) :
    ReachesOne step n ↔ ∃ b, Admissible b ∧ Source n b ∧ 0 < b 1 := by
  rw [reachesOne_iff_shortcut]
  constructor
  · rintro ⟨t, hit⟩
    have loop : orbit shortcut 2 (orbit shortcut t n) = orbit shortcut t n := by
      rw [hit]
      decide +kernel
    have eq : Source n (green n t 2) := residual_green pos (by decide) loop
    obtain ⟨_, fin⟩ := green_finite n t 2
    obtain ⟨_, bound⟩ := finite_bounded fin
    have adm := bounded_admissible bound
    exact ⟨_, adm, eq, (eq.support adm pos 1).mpr ⟨t, hit⟩⟩
  · rintro ⟨_, adm, eq, lt⟩
    exact (eq.support adm pos 1).mp lt

theorem collatz_iff_source :
    CollatzConjecture ↔ ∀ n, 0 < n → ∃ b, Admissible b ∧ Source n b ∧ 0 < b 1 := by
  exact forall_congr' fun _ => forall_congr' fun pos => reachesOne_iff_source pos

end Dual
end ConjectureLab.Collatz
