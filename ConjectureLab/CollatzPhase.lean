module

public import ConjectureLab.CollatzPeriodClocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Comparing two positions of a shortcut cycle

For a displacement q and an integer clock c, compare
3^a x with 3^c T^q(x), where a is the odd count in that window.
A constant strict order around a lap determines the sign of
q u - c p. The proof multiplies integer inequalities.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Periods
open Finset

variable {n p x y q c : ℕ}

theorem Lap.visit (h : Lap n p) (i : ℕ) : orbit shortcut i n ∈ vertices n p := by
  refine mem_image.mpr ⟨i % p, mem_range.mpr (Nat.mod_lt i h.long), ?_⟩
  have e := shortcut_orbit_add (p * (i / p)) (i % p) n
  rw [Nat.div_add_mod, returns_mul h.loop] at e
  exact e.symm

theorem Lap.back (h : Lap n p) (hx : x ∈ vertices n p) :
    ∃ i, orbit shortcut i x = n := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  refine ⟨p-i, ?_⟩
  rw [← shortcut_orbit_add, Nat.add_sub_of_le (mem_range.mp hi).le, h.loop]

theorem Lap.forward (h : Lap n p) (hx : x ∈ vertices n p) (i : ℕ) :
    orbit shortcut i x ∈ vertices n p := by
  obtain ⟨j, _, rfl⟩ := mem_image.mp hx
  rw [← shortcut_orbit_add]
  exact h.visit _

theorem Lap.after (h : Lap n p) (hx : x ∈ vertices n p) :
    shortcut x ∈ vertices n p :=
  h.forward hx 1

theorem Lap.parent (h : Lap n p) (hy : y ∈ vertices n p) :
    ∃ x ∈ vertices n p, shortcut x = y := by
  have loop : orbit shortcut p y = y := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    exact returns_after h.loop i
  refine ⟨_, h.forward hy (p-1), ?_⟩
  change orbit shortcut 1 (orbit shortcut (p-1) y) = y
  rw [← shortcut_orbit_add, Nat.sub_add_cancel h.long, loop]

theorem Lap.vertex_pos (h : Lap n p) (hx : x ∈ vertices n p) : 0 < x := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  exact shortcut_positive h.pos i

theorem Lap.unit_three (h : Lap n p) (hx : x ∈ vertices n p) : ¬3 ∣ x := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  have pos := shortcut_positive h.pos i
  have loop := returns_after h.loop i
  obtain ⟨j, e⟩ : ∃ j, p = j+1 := ⟨p-1, by have := h.long; omega⟩
  rw [e, shortcut_orbit_add j 1] at loop
  change shortcut (orbit shortcut j (orbit shortcut i n)) = orbit shortcut i n at loop
  intro tri
  have tw : orbit shortcut j (orbit shortcut i n) = 2 * orbit shortcut i n := by
    rw [shortcut] at loop
    split at loop <;> omega
  have le := multiple_three_ancestor (Nat.dvd_trans tri (Nat.dvd_mul_left _ _)) tw
  omega

/-- Distinct units at three stay distinct under arbitrary ternary lifts. -/
theorem scaled_ne {a b : ℕ} (hx : ¬3 ∣ x) (hy : ¬3 ∣ y) (ne : x ≠ y) :
    3^a * x ≠ 3^b * y := by
  intro eq
  rcases lt_trichotomy a b with lt | e | lt
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le lt.le
    rw [pow_add, mul_assoc] at eq
    have z := Nat.mul_left_cancel (by positivity) eq
    apply hx
    rw [z]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (show 1 ≤ d by omega)) _
  · rw [e] at eq
    exact ne (Nat.mul_left_cancel (by positivity) eq)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le lt.le
    rw [pow_add, mul_assoc] at eq
    have z := Nat.mul_left_cancel (by positivity) eq.symm
    apply hy
    rw [z]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (show 1 ≤ d by omega)) _

theorem Lap.phase_ne (h : Lap n p) (hx : x ∈ vertices n p) (hq : 0 < q)
    (short : q < p) (c : ℕ) :
    3^oddSteps q x * x ≠ 3^c * orbit shortcut q x :=
  scaled_ne (h.unit_three hx) (h.unit_three (h.forward hx q))
    fun e => (h.least hx hq e.symm).not_gt short

theorem Lap.lap_counts (h : Lap n p) (j : ℕ) :
    oddSteps (p*j) n = oddSteps p n * j := by
  induction j with
  | zero => simp [oddSteps]
  | succ j ih =>
    rw [Nat.mul_succ, oddSteps_add, returns_mul h.loop, ih, Nat.mul_succ]

private theorem power_comparison (h : Lap n p) (R : ℕ → ℕ → Prop)
    (trans : ∀ {a b d}, R a b → R b d → R a d)
    (scale : ∀ {a b d}, 0 < d → R a b → R (d*a) (d*b))
    (order : ∀ x ∈ vertices n p, R (3^oddSteps q x * x) (3^c * orbit shortcut q x)) :
    R (3^(oddSteps p n * q) * n) (3^(c*p) * n) := by
  have step (k : ℕ) :
      R (3^oddSteps (q*(k+1)) n * n) (3^(c*(k+1)) * orbit shortcut (q*(k+1)) n) := by
    induction k with
    | zero => simpa using order n h.start
    | succ k ih =>
      rw [Nat.mul_succ q, Nat.mul_succ c, oddSteps_add, shortcut_orbit_add, pow_add, pow_add]
      rw [Nat.mul_comm (3 ^ oddSteps (q * (k + 1)) n), Nat.mul_assoc, Nat.mul_assoc]
      refine trans (scale (by positivity) ih) ?_
      rw [Nat.mul_left_comm]
      exact scale (by positivity) (order _ (h.visit _))
  have endpt := step (p-1)
  rw [Nat.sub_add_cancel h.long, Nat.mul_comm q p, h.lap_counts, returns_mul h.loop] at endpt
  exact endpt

theorem Lap.phase_lt (h : Lap n p)
    (order : ∀ x ∈ vertices n p, 3^oddSteps q x * x < 3^c * orbit shortcut q x) :
    oddSteps p n * q < c*p := by
  have lt := power_comparison h (· < ·) (fun a b => lt_trans a b)
    (fun hp e => Nat.mul_lt_mul_of_pos_left e hp) order
  exact lt_of_not_ge fun le => lt.not_ge
    (Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by decide) le))

theorem Lap.phase_gt (h : Lap n p)
    (order : ∀ x ∈ vertices n p, 3^c * orbit shortcut q x < 3^oddSteps q x * x) :
    c*p < oddSteps p n * q := by
  have lt := power_comparison h (q := q) (c := c) (· > ·) (fun a b => lt_trans b a)
    (fun hp e => Nat.mul_lt_mul_of_pos_left e hp) order
  exact lt_of_not_ge fun le => lt.not_ge
    (Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by decide) le))


/-- A downward crossing of the normalized order at the next shortcut step. -/
def Crossing (q c x : ℕ) : Prop :=
  3^oddSteps q x * x < 3^c * orbit shortcut q x ∧
  3^c * orbit shortcut q (shortcut x) < 3^oddSteps q (shortcut x) * shortcut x

/-- With no downward crossing the comparison is constant with the
sign predicted by the whole lap. -/
theorem Lap.phase_order (h : Lap n p) (hq : 0 < q) (short : q < p)
    (avoid : ∀ x ∈ vertices n p, ¬ Crossing q c x) :
    (oddSteps p n * q < c*p ∧
      ∀ x ∈ vertices n p, 3^oddSteps q x * x < 3^c * orbit shortcut q x) ∨
    (c*p < oddSteps p n * q ∧
      ∀ x ∈ vertices n p, 3^c * orbit shortcut q x < 3^oddSteps q x * x) := by
  let Up (x : ℕ) := 3^oddSteps q x * x < 3^c * orbit shortcut q x
  have carry (x : ℕ) (hx : x ∈ vertices n p) (up : Up x) (i : ℕ) :
      Up (orbit shortcut i x) := by
    induction i with
    | zero => exact up
    | succ i ih =>
      have mem := h.forward hx i
      rw [shortcut_orbit_add i 1]
      change Up (shortcut (orbit shortcut i x))
      exact lt_of_le_of_ne (le_of_not_gt fun down => avoid _ mem ⟨ih, down⟩)
        (h.phase_ne (h.after mem) hq short c)
  by_cases pos : Up n
  · have all : ∀ x ∈ vertices n p, Up x := by
      rintro _ hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact carry n h.start pos i
    exact Or.inl ⟨h.phase_lt all, all⟩
  · have all : ∀ x ∈ vertices n p, 3^c * orbit shortcut q x < 3^oddSteps q x * x := by
      intro x hx
      apply lt_of_le_of_ne _ (h.phase_ne hx hq short c).symm
      apply le_of_not_gt
      intro up
      obtain ⟨i, ret⟩ := h.back hx
      apply pos
      exact ret ▸ carry x hx up i
    exact Or.inr ⟨h.phase_gt all, all⟩

theorem Lap.crossing (h : Lap n p) (hq : 0 < q) (short : q < p)
    (resonance : oddSteps p n * q = c*p) : ∃ x ∈ vertices n p, Crossing q c x := by
  by_contra! avoid
  rcases h.phase_order hq short avoid with ⟨lt, _⟩ | ⟨lt, _⟩ <;> omega

end Periods
end ConjectureLab.Collatz
