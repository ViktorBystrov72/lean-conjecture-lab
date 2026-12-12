module

public import ConjectureLab.CollatzPhaseRanks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Ternary lifts at the reduced positions of a lap

For p = d r and u = d s, compare d labels i in [0,d), one at
each position i r + t. Scale by a power of three so that all the
updates in one row have the same denominator. The intervals swept
out by the updates are nested whenever they overlap.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Periods
open Finset

namespace Grid

variable {n p d r s t i j : ℕ}

structure Schedule (n p d r s : ℕ) : Prop where
  lap : Lap n p
  steps : p = d*r
  odds : oddSteps p n = d*s

def value (n r t i : ℕ) := orbit shortcut (i*r+t) n

def expo (n p r s t i : ℕ) := p + i*s - oddSteps (i*r+t) n

def row (n p r s t i : ℕ) := 3^expo n p r s t i * value n r t i

theorem Schedule.width (g : Schedule n p d r s) : 0 < r :=
  Nat.pos_of_mul_pos_left (g.steps ▸ g.lap.long : 0 < d*r)

theorem Schedule.le (g : Schedule n p d r s) (ht : t ≤ r) (hi : i < d) :
    i*r+t ≤ p := by
  have h := Nat.mul_le_mul_right r (show i+1 ≤ d from hi)
  rw [Nat.succ_mul, ← g.steps] at h
  omega

theorem Schedule.lt (g : Schedule n p d r s) (ht : t < r) (hi : i < d) :
    i*r+t < p :=
  lt_of_lt_of_le (Nat.add_lt_add_left ht _) (g.le le_rfl hi)

theorem Schedule.simple (g : Schedule n p d r s) (t : ℕ) :
    Rows.Strict d (row n p r s t) := by
  intro i hi j hj eq
  have bi := mem_range.mp hi
  have bj := mem_range.mp hj
  have unique : value n r t i = value n r t j := by
    by_contra! ne
    exact scaled_ne (g.lap.unit_three (g.lap.visit (i*r+t)))
      (g.lap.unit_three (g.lap.visit (j*r+t))) ne eq
  unfold value at unique
  rw [Nat.add_comm _ t, Nat.add_comm _ t, shortcut_orbit_add, shortcut_orbit_add] at unique
  have pi := Nat.mul_lt_mul_of_pos_right bi g.width
  have pj := Nat.mul_lt_mul_of_pos_right bj g.width
  rw [← g.steps] at pi pj
  exact Nat.mul_right_cancel g.width (g.lap.offset_unique (g.lap.visit t) pi pj unique)

theorem Schedule.wrap (g : Schedule n p d r s) :
    row n p r s 0 d = row n p r s 0 0 := by
  simp [row, expo, value, ← g.steps, g.odds, oddSteps, orbit, g.lap.loop]

theorem Schedule.last (g : Schedule n p d r s) (hi : i < d) :
    3^s * row n p r s r i = row n p r s 0 (Rows.rotate d i) := by
  have bound := (oddSteps_le (i*r+r) n).trans (g.le le_rfl hi)
  have jump : 3^s * row n p r s r i = row n p r s 0 (i+1) := by
    unfold row expo value
    rw [← mul_assoc, ← pow_add, Nat.succ_mul, Nat.succ_mul, Nat.add_zero,
      show s+(p+i*s-oddSteps (i*r+r) n) = p+(i*s+s)-oddSteps (i*r+r) n by omega]
  rw [jump, Rows.rotate]
  split
  · rfl
  · rw [show i+1 = d by omega, g.wrap]

theorem Schedule.update (g : Schedule n p d r s) (ht : t < r) (hi : i < d) :
    6 * row n p r s (t+1) i =
      3^expo n p r s t i * (3*value n r t i + value n r t i % 2) := by
  have small := (oddSteps_le (i*r+t) n).trans_lt (g.lt ht hi)
  let x := value n r t i
  have step : value n r (t+1) i = shortcut x := by
    unfold value
    rw [← Nat.add_assoc, shortcut_orbit_add]
    rfl
  have cnt : oddSteps (i*r+(t+1)) n =
      oddSteps (i*r+t) n + oddSteps 1 x := by
    rw [← Nat.add_assoc, oddSteps_add]
    rfl
  have balance : expo n p r s t i = expo n p r s (t+1) i + oddSteps 1 x := by
    have := oddSteps_le 1 x
    unfold expo
    rw [cnt]
    omega
  have local_step : 6 * shortcut x = 3^oddSteps 1 x * (3*x + x % 2) := by
    rcases Nat.mod_two_eq_zero_or_one x with ev | odd
    · simp [shortcut, oddSteps, ev]; omega
    · simp [shortcut, oddSteps, odd]; omega
  rw [row, step, Nat.mul_left_comm, local_step, ← Nat.mul_assoc, ← pow_add, ← balance]

private theorem cap {a b x y : ℕ} (before : 3^a*x < 3^b*y)
    (after : 3^b*(3*y+y%2) < 3^a*(3*x+x%2)) :
    x%2 = 1 ∧ 3*(3^b*y) < 3^a*(3*x+1) := by
  have lo : 3*(3^b*y) ≤ 3^b*(3*y+y%2) := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have h := lo.trans_lt after
  rcases Nat.mod_two_eq_zero_or_one x with ev | odd
  · rw [ev, Nat.add_zero, Nat.mul_left_comm (3^a) 3 x] at h
    omega
  exact ⟨odd, by rwa [odd] at h⟩

private theorem inside {a b x y : ℕ} (before : 3^a*x < 3^b*y)
    (odd : x%2 = 1) (hi : 3*(3^b*y) < 3^a*(3*x+1)) :
    3^b*(3*y+y%2) < 3^a*(3*x+x%2) := by
  obtain ⟨e, he, eq, _, lt⟩ := ternary_gap before hi
  rw [eq, pow_add, Nat.mul_assoc, odd]
  apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
  obtain ⟨k, ke⟩ : ∃ k, e = k+1 := ⟨e-1, by omega⟩
  rw [ke, pow_succ, Nat.mul_right_comm] at lt ⊢
  omega

theorem Schedule.nested (g : Schedule n p d r s) (ht : t < r) :
    Rows.Nested d (row n p r s t) (row n p r s (t+1)) := by
  intro i hi j hj k hk ik kj ji
  have cmp := Nat.mul_lt_mul_of_pos_left ji (by decide : 0 < 6)
  rw [g.update ht hj, g.update ht hi] at cmp
  obtain ⟨odd, lt⟩ := cap (ik.trans kj) cmp
  apply Nat.lt_of_mul_lt_mul_left (a := 6)
  rw [g.update ht hk, g.update ht hi]
  exact inside ik odd ((Nat.mul_lt_mul_of_pos_left kj (by decide : 0 < 3)).trans lt)

theorem Schedule.target (g : Schedule n p d r s) (ht : t < r) (hj : j < d)
    (turn : Rows.Turn d (row n p r s t) (row n p r s (t+1)) j) :
    ∃ i < d, Mark (value n r t i) (value n r t j) := by
  obtain ⟨i, hi, ij, ji⟩ := turn
  have cmp := Nat.mul_lt_mul_of_pos_left ji (by decide : 0 < 6)
  rw [g.update ht hj, g.update ht hi] at cmp
  obtain ⟨odd, lt⟩ := cap ij cmp
  obtain ⟨e, he, _, lo, up⟩ := ternary_gap ij lt
  exact ⟨i, hi, odd, e, he, lo, up⟩


theorem Schedule.label (g : Schedule n p d r s) {k : ℕ} (pos : 0 < k) (hk : k < d) :
    ∃ t < r, ∃ j < d, Rows.rank d (row n p r s t) j = k ∧
      ∃ i < d, Mark (value n r t i) (value n r t j) := by
  obtain ⟨t, ht, j, hj, eq, sw⟩ := Rows.forced (F := row n p r s)
    (fun t _ => g.simple t) (fun _ => g.nested)
    (fun _ hi => Rows.rotated_rank (by positivity : 0 < 3^s) (fun _ => g.last) hi) pos hk
  exact ⟨t, ht, j, hj, eq, g.target ht hj sw⟩

private theorem index_unique {a b f w : ℕ} (g : Schedule n p d r s)
    (ha : a < r) (hb : b < r) (hf : f < d) (hw : w < d)
    (eq : value n r a f = value n r b w) : a = b ∧ f = w := by
  have time := g.lap.simple (mem_range.mpr (g.lt ha hf)) (mem_range.mpr (g.lt hb hw)) eq
  have mod : a = b := by
    have e := congrArg (fun x => x % r) time
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mul_comm f r,
      Nat.mul_comm w r] using e
  rw [mod] at time
  exact ⟨mod, Nat.mul_right_cancel g.width (Nat.add_right_cancel time)⟩

theorem Schedule.distinct (g : Schedule n p d r s) :
    ∃ A : Finset ℕ, A.card+1 = d ∧
      ∀ y ∈ A, y ∈ vertices n p ∧ ∃ x ∈ vertices n p, Mark x y := by
  have dp : 0 < d := Nat.pos_of_mul_pos_right (g.steps ▸ g.lap.long : 0 < d*r)
  have each (k : ℕ) : ∃ t j, k < d-1 → t < r ∧ j < d ∧
      Rows.rank d (row n p r s t) j = k+1 ∧
      ∃ i < d, Mark (value n r t i) (value n r t j) := by
    by_cases hi : k < d-1
    · obtain ⟨t, ht, j, hj, eq, mark⟩ := g.label (Nat.succ_pos k) (by omega)
      exact ⟨t, j, fun _ => ⟨ht, hj, eq, mark⟩⟩
    exact ⟨0, 0, fun lt => (hi lt).elim⟩
  choose t j witness using each
  let target (k : ℕ) := value n r (t k) (j k)
  have inj : Set.InjOn target ↑(range (d-1)) := by
    intro a ha b hb eq
    obtain ⟨ta, ja, ea, _⟩ := witness a (mem_range.mp ha)
    obtain ⟨tb, jb, eb, _⟩ := witness b (mem_range.mp hb)
    obtain ⟨ts, js⟩ := index_unique g ta tb ja jb eq
    rw [ts, js, eb] at ea
    omega
  refine ⟨(range (d-1)).image target, ?_, ?_⟩
  · rw [card_image_of_injOn inj, card_range]
    omega
  · intro y hy
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
    obtain ⟨_, _, _, i, _, hit⟩ := witness k (mem_range.mp hk)
    exact ⟨g.lap.visit _, value n r (t k) i, g.lap.visit _, hit⟩

end Grid

/-- Marked endpoints, not just ordered pairs, are counted. -/
theorem Lap.distinct_targets {n p : ℕ} (h : Lap n p) :
    ∃ A : Finset ℕ, A.card+1 = Nat.gcd p (oddSteps p n) ∧
      ∀ y ∈ A, y ∈ vertices n p ∧ ∃ x ∈ vertices n p, Mark x y := by
  obtain ⟨r, hp⟩ := Nat.gcd_dvd_left p (oddSteps p n)
  obtain ⟨s, hu⟩ := Nat.gcd_dvd_right p (oddSteps p n)
  exact Grid.Schedule.distinct (n := n) (p := p) (r := r) (s := s) ⟨h, hp, hu⟩

end Periods
end ConjectureLab.Collatz
