module

public import ConjectureLab.CollatzPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The ternary prefix at an inversion

A crossing can occur only at an odd input x. The other vertex y
has the ternary digits of x followed by a zero and at least one
more digit. The strict endpoints are important.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Periods
open Finset

variable {n p x y q c : ℕ}

/-- A ternary cylinder with the left endpoint removed. -/
def Mark (x y : ℕ) : Prop :=
  x % 2 = 1 ∧ ∃ r ≥ 2, 3^r*x < y ∧ 3*y < 3^r*(3*x+1)

private theorem cut_bound {a b : ℕ} (lo : 3^a*x < 3^c*y)
    (hi : 3^c * shortcut y < 3^b * shortcut x)
    (change : a + oddSteps 1 y = b + oddSteps 1 x) :
    x % 2 = 1 ∧ 3*(3^c*y) < 3^a*(3*x+1) := by
  have matchP : 3^oddSteps 1 x * 3^b = 3^oddSteps 1 y * 3^a := by
    rw [← pow_add, ← pow_add, show oddSteps 1 x + b = oddSteps 1 y + a by omega]
  have left : 3^oddSteps 1 y * y ≤ 2 * shortcut y :=
    (shortcut_envelope 1 y).1
  have lt : 3^oddSteps 1 x * (3^c*y) < 3^a*(2*shortcut x) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 3^oddSteps 1 y)
    calc
      _ = 3^oddSteps 1 x * 3^c * (3^oddSteps 1 y * y) := by ring
      _ ≤ 3^oddSteps 1 x * 3^c * (2 * shortcut y) := Nat.mul_le_mul_left _ left
      _ = 2 * 3^oddSteps 1 x * (3^c * shortcut y) := by ring
      _ < 2 * 3^oddSteps 1 x * (3^b * shortcut x) :=
        Nat.mul_lt_mul_of_pos_left hi (by positivity)
      _ = (3^oddSteps 1 x * 3^b) * (2 * shortcut x) := by ring
      _ = _ := by rw [matchP, mul_assoc]
  rcases Nat.mod_two_eq_zero_or_one x with even | odd
  · have e : 2*shortcut x = x := by simp [shortcut, even]; omega
    simp [oddSteps, even, e] at lt
    omega
  · have e : 2*shortcut x = 3*x+1 := by simp [shortcut, odd]; omega
    exact ⟨odd, by simpa [oddSteps, odd, e] using lt⟩

/-- A point of a ternary grid strictly inside the first third
of another cell must lie at least two levels deeper. -/
theorem ternary_gap {a : ℕ} (lo : 3^a*x < 3^c*y)
    (hi : 3*(3^c*y) < 3^a*(3*x+1)) :
    ∃ r ≥ 2, a = c+r ∧ 3^r*x < y ∧ 3*y < 3^r*(3*x+1) := by
  have large : c+1 < a := by
    by_contra! le
    obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le le
    have eq : 3*(3^c*y) = 3^a*(3^d*y) := by
      rw [← mul_assoc, ← mul_assoc, ← pow_add, ← e, pow_succ, Nat.mul_comm 3 (3^c)]
    have l : 3*x < 3^d*y := by
      apply Nat.lt_of_mul_lt_mul_left (a := 3^a)
      rw [← eq, Nat.mul_left_comm]
      exact Nat.mul_lt_mul_of_pos_left lo (by decide)
    rw [eq] at hi
    have := Nat.lt_of_mul_lt_mul_left hi
    omega
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show c ≤ a by omega)
  rw [pow_add, Nat.mul_assoc] at lo
  rw [pow_add, Nat.mul_left_comm, Nat.mul_assoc] at hi
  exact ⟨r, by omega, rfl, Nat.lt_of_mul_lt_mul_left lo, Nat.lt_of_mul_lt_mul_left hi⟩

theorem Crossing.digits (h : Crossing q c x) :
    x % 2 = 1 ∧ ∃ r ≥ 2, oddSteps q x = c+r ∧
      3^r*x < orbit shortcut q x ∧ 3*orbit shortcut q x < 3^r*(3*x+1) := by
  have e : oddSteps q x + oddSteps 1 (orbit shortcut q x) =
      oddSteps q (shortcut x) + oddSteps 1 x := by
    rw [← oddSteps_add, Nat.add_comm q, oddSteps_add]
    change oddSteps 1 x + oddSteps q (shortcut x) = _
    omega
  have upper := h.2
  rw [show orbit shortcut q (shortcut x) = shortcut (orbit shortcut q x) by
    change orbit shortcut q (orbit shortcut 1 x) = orbit shortcut 1 (orbit shortcut q x)
    rw [← shortcut_orbit_add, Nat.add_comm, shortcut_orbit_add]] at upper
  obtain ⟨odd, hi⟩ := cut_bound h.1 upper e
  exact ⟨odd, ternary_gap h.1 hi⟩

theorem Crossing.mark (h : Crossing q c x) : Mark x (orbit shortcut q x) := by
  obtain ⟨odd, r, hr, _, a⟩ := h.digits
  exact ⟨odd, r, hr, a⟩


private theorem cut_return {a b r : ℕ} (odd : x % 2 = 1)
    (change : a + oddSteps 1 y = b + oddSteps 1 x)
    (hr : 2 ≤ r) (count : a = c+r) (hi : 3*y < 3^r*(3*x+1)) :
    3^c * shortcut y < 3^b * shortcut x := by
  have xe : 2 * shortcut x = 3*x+1 := by simp [shortcut, odd]; omega
  have eq : oddSteps 1 x = 1 := by simp [oddSteps, odd]
  rw [eq] at change
  obtain ⟨s, er⟩ : ∃ s, r = s+1 := ⟨r-1, by omega⟩
  rw [er, pow_succ, Nat.mul_right_comm] at hi
  rcases Nat.mod_two_eq_zero_or_one y with ye | yo
  · have ye' : 2 * shortcut y = y := by simp [shortcut, ye]; omega
    have ev : oddSteps 1 y = 0 := by simp [oddSteps, ye]
    have be : b = c+s := by omega
    rw [be, pow_add, Nat.mul_assoc]
    apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
    rw [← xe, Nat.mul_left_comm] at hi
    omega
  · have yo' : 2 * shortcut y = 3*y+1 := by simp [shortcut, yo]; omega
    have ev : oddSteps 1 y = 1 := by simp [oddSteps, yo]
    have be : b = c+(s+1) := by omega
    rw [be, pow_add, Nat.mul_assoc]
    apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
    apply Nat.lt_of_mul_lt_mul_left (a := 2)
    rw [yo', Nat.mul_left_comm 2, xe, pow_succ, Nat.mul_right_comm]
    omega

/-- For a fixed displacement, the prefix condition exactly detects
whether some comparison changes from positive to negative. -/
theorem mark_iff_crossing (q x : ℕ) :
    Mark x (orbit shortcut q x) ↔ ∃ c, Crossing q c x := by
  refine ⟨?_, fun ⟨_, h⟩ => h.mark⟩
  rintro ⟨odd, r, hr, lo, hi⟩
  have le : r ≤ oddSteps q x := by
    by_contra! lt
    have small := (shortcut_digit_split q x).2.2
    have l : 3^(oddSteps q x + 1) * x < orbit shortcut q x :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) lt)) lo
    rw [pow_succ, mul_assoc] at l
    have z : 3*x ≤ orbit shortcut q x / 3^oddSteps q x :=
      (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [Nat.mul_comm]; exact l.le)
    rw [← small] at z
    have := Nat.div_le_self x (2^q)
    omega
  obtain ⟨c, count⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_comm] at count
  refine ⟨c, ?_, ?_⟩
  · rw [count, pow_add, Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left lo (by positivity)
  · have e : oddSteps q x + oddSteps 1 (orbit shortcut q x) =
        oddSteps q (shortcut x) + oddSteps 1 x := by
      rw [← oddSteps_add, Nat.add_comm q, oddSteps_add]
      change oddSteps 1 x + oddSteps q (shortcut x) = _
      omega
    rw [show orbit shortcut q (shortcut x) = shortcut (orbit shortcut q x) by
      change orbit shortcut q (orbit shortcut 1 x) = orbit shortcut 1 (orbit shortcut q x)
      rw [← shortcut_orbit_add, Nat.add_comm, shortcut_orbit_add]]
    exact cut_return odd e hr count hi

theorem Mark.nine (mark : Mark x y) :
    y = 9*x+1 ∨ y = 9*x+2 ∨ 27*x < y := by
  obtain ⟨_, r, hr, lo, hi⟩ := mark
  rcases hr.eq_or_lt with eq | lt
  · subst r
    norm_num at lo hi
    omega
  · have le : 3^3*x ≤ 3^r*x := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) lt)
    exact Or.inr (Or.inr (le.trans_lt lo))

end Periods
end ConjectureLab.Collatz
