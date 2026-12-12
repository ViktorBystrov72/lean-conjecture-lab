module

public import ConjectureLab.CollatzBernstein
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Aperiodic real branch trajectories are eventually injective

A collision forces every earlier state to have odd denominator.
If collisions occur arbitrarily late, every branch decision is then
forced by the current state. A first collision would yield identical
tails of the decision word. This also applies to real trajectories
that do not arise from a convergent Bernstein series.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Bernstein

def OddDen (x : ℝ) : Prop := ∃ a b : ℤ, Odd a ∧ (a : ℝ) * x = b

theorem follow_add (w : Word) (k t : ℕ) (x : ℝ) :
    follow w (k+t) x = follow (drop k w) t (follow w k x) := by
  simp only [follow, ones_add, offset_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, pow_add]
  field_simp
  ring

/-- A repeated state forces the initial value to have odd denominator.
This uses only the cleared affine identity for the two prefixes. -/
theorem oddDen_of_collision {w : Word} {x : ℝ} {i j : ℕ}
    (lt : i < j) (eq : follow w i x = follow w j x) : OddDen x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le lt.le
  have pos : k ≠ 0 := by omega
  refine ⟨(3 : ℤ) ^ ones w (i+k) - 2 ^ k * 3 ^ ones w i,
    2 ^ k * (offset w i : ℤ) - offset w (i+k), ?_, ?_⟩
  · have odd : Odd (3 : ℤ) := ⟨1, by norm_num⟩
    have even : Even (2 : ℤ) := ⟨1, by norm_num⟩
    exact odd.pow.sub_even ((even.pow_of_ne_zero pos).mul_right _)
  · rw [follow, follow, pow_add] at eq
    field_simp at eq
    push_cast
    linarith

/-- One of the two branches must leave the rationals with odd
denominator. Indeed the two outputs satisfy 2(y₁ - 3 y₀) = 1. -/
theorem incompatible_branches {x : ℝ}
    (zero : OddDen (x / 2)) (one : OddDen ((3*x+1) / 2)) : False := by
  obtain ⟨a, b, ha, h⟩ := zero
  obtain ⟨c, d, hc, g⟩ := one
  have eq : (a : ℝ) * c = 2 * (a * (d : ℝ) - 3 * c * (b : ℝ)) := by
    rw [← h, ← g]
    ring
  have cast : a * c = 2 * (a * d - 3 * c * b) := by exact_mod_cast eq
  obtain ⟨v, hv⟩ := ha.mul hc
  omega

theorem bit_of_oddDen {w : Word} {x : ℝ} {i j : ℕ}
    (eq : follow w i x = follow w j x)
    (left : OddDen (follow w (i+1) x)) (right : OddDen (follow w (j+1) x)) :
    w i = w j := by
  rw [follow_step, eq] at left
  rw [follow_step] at right
  cases hi : w i <;> cases hj : w j <;> try rfl
  · simp only [hi, Bool.toNat_false, pow_zero, one_mul, Nat.cast_zero, add_zero] at left
    simp only [hj, Bool.toNat_true, pow_one, Nat.cast_one] at right
    exact (incompatible_branches left right).elim
  · simp only [hi, Bool.toNat_true, pow_one, Nat.cast_one] at left
    simp only [hj, Bool.toNat_false, pow_zero, one_mul, Nat.cast_zero, add_zero] at right
    exact (incompatible_branches right left).elim

theorem tails_eq_of_oddDen {w : Word} {x : ℝ} {i j : ℕ}
    (all : ∀ t, OddDen (follow w t x)) (same : follow w i x = follow w j x) :
    drop i w = drop j w := by
  have state (t : ℕ) : follow w (i+t) x = follow w (j+t) x := by
    induction t with
    | zero => exact same
    | succ t ih =>
      rw [← Nat.add_assoc, ← Nat.add_assoc, follow_step, follow_step,
        bit_of_oddDen ih (all _) (all _), ih]
  exact funext fun t => bit_of_oddDen (state t) (all _) (all _)

/-- For an aperiodic word any repeated states are confined to a finite
initial part. This is weaker than having no collisions at all. -/
theorem Aperiodic.eventually_distinct {w : Word} (aper : Aperiodic w) (x : ℝ) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ j > i, follow w i x ≠ follow w j x := by
  by_contra! often
  have all (t : ℕ) : OddDen (follow w t x) := by
    obtain ⟨i, ti, j, ij, eq⟩ := often t
    apply oddDen_of_collision (w := drop t w) (i := i-t) (j := j-t) (by omega)
    rwa [← follow_add, ← follow_add, Nat.add_sub_of_le ti, Nat.add_sub_of_le (by omega : t ≤ j)]
  obtain ⟨i, _, j, lt, same⟩ := often 0
  exact aper i j lt (tails_eq_of_oddDen all same)

/-- Unrelated to the question of integer escape. Every aperiodic word
induces infinitely many different real states from any real start. -/
theorem Aperiodic.infinite_range {w : Word} (aper : Aperiodic w) (x : ℝ) :
    (Set.range fun t => follow w t x).Infinite := by
  obtain ⟨N, distinct⟩ := aper.eventually_distinct x
  have inj : Function.Injective (fun t => follow w (N+t) x) := by
    intro i j eq
    rcases lt_trichotomy i j with lt | eq' | gt
    · exact (distinct (N+i) (by omega) (N+j) (by omega) eq).elim
    · exact eq'
    · exact (distinct (N+j) (by omega) (N+i) (by omega) eq.symm).elim
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨i, rfl⟩
  exact ⟨N+i, rfl⟩

end Bernstein
end ConjectureLab.Collatz
