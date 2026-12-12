module

public import ConjectureLab.CollatzChoiceRoutes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import Mathlib.Data.Nat.Log

/-!
# A uniform barrier for the enlarged graph

A path is above a floor if it never visits a smaller state, including
during ternary deletions. We stop at the first time when the binary
precision times the uncancelled ternary scale exceeds the start.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Choices
open Finset

inductive Above (B : ℕ) : ℕ → ℕ → ℕ → Prop
  | start (n : ℕ) : B ≤ n → Above B 0 n n
  | binary {t n x y : ℕ} : Above B t n x → Allowed x y → B ≤ y → Above B (t+1) n y
  | ternary {t n x : ℕ} : Above B t n x → B ≤ x / 3 → Above B t n (x/3)

def Crosses (B k n : ℕ) : Prop :=
  ∃ t j y : ℕ, t ≤ k ∧ Walk t (n / 3 ^ j) y ∧ B ≤ y ∧ n < 2 ^ t * 3 ^ j ∧ 2 ^ t * 3 ^ j ≤ 3*n

theorem Above.cut {B t n y : ℕ} (h : Above B t n y) (pos : 0 < B) :
    Crosses B t n ∨ ∃ j, Walk t (n / 3 ^ j) y ∧ 2 ^ t * 3 ^ j ≤ n := by
  induction h with
  | start n hn => exact .inr ⟨0, by simp [Walk], by simp; omega⟩
  | @binary t n x y _ step big ih =>
    rcases ih with ⟨i, j, z, bound, rest⟩ | ⟨j, path, le⟩
    · exact .inl ⟨i, j, z, by omega, rest⟩
    have next := path.append (t := 1) ⟨y, step, rfl⟩
    by_cases lt : n < 2 ^ (t+1) * 3 ^ j
    · exact .inl ⟨t+1, j, y, le_rfl, next, big, lt, by rw [pow_succ', Nat.mul_assoc]; omega⟩
    · exact .inr ⟨j, next, Nat.le_of_not_lt lt⟩
  | @ternary t n x _ big ih =>
    rcases ih with done | ⟨j, path, le⟩
    · exact .inl done
    rcases path.drop_three with same | drop
    · exact .inr ⟨j, same, le⟩
    rw [Nat.div_div_eq_div_mul, ← pow_succ] at drop
    by_cases lt : n < 2 ^ t * 3 ^ (j+1)
    · exact .inl ⟨t, j+1, x/3, le_rfl, drop, big, lt, by rw [pow_succ, ← Nat.mul_assoc]; omega⟩
    · exact .inr ⟨j+1, drop, Nat.le_of_not_lt lt⟩

theorem Above.crosses {B t n y : ℕ} (h : Above B t n y) (pos : 0 < B)
    (clock : n < 2 ^ t) : Crosses B t n := by
  rcases h.cut pos with done | ⟨j, _, le⟩
  · exact done
  · exact (not_lt_of_ge ((Nat.le_mul_of_pos_right _ (by positivity)).trans le) clock).elim

/-- Append at most r base-three digits to one of a finite set of heads. -/
def layers (E : Finset ℕ) (r : ℕ) : Finset ℕ :=
  (range (r+1)).biUnion fun j =>
    (E ×ˢ range (3 ^ j)).image fun z => 3 ^ j * z.1 + z.2

theorem layers_card (E : Finset ℕ) (r : ℕ) :
    (layers E r).card ≤ E.card * (2 * 3 ^ r) := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ j ∈ range (r+1), E.card * 3 ^ j := by
      apply sum_le_sum
      intro j _
      exact card_image_le.trans (by rw [card_product, card_range])
    _ ≤ E.card * (2 * 3 ^ r) := by
      induction r with
      | zero => simp; omega
      | succ r ih =>
        rw [sum_range_succ, pow_succ]
        linarith [Nat.zero_le (E.card * 3 ^ r)]

theorem layers_mem {E : Finset ℕ} {n j r : ℕ} (le : j ≤ r) (head : n / 3 ^ j ∈ E) :
    n ∈ layers E r :=
  mem_biUnion.mpr ⟨j, mem_range.mpr (by omega), mem_image.mpr
    ⟨(n / 3 ^ j, n % 3 ^ j), mem_product.mpr ⟨head,
      mem_range.mpr (Nat.mod_lt _ (by positivity))⟩, Nat.div_add_mod _ _⟩⟩

noncomputable def cover (k a : ℕ) : Finset ℕ :=
  (range (k+1)).biUnion fun t =>
    layers (residues t a) (Nat.log 3 (3 * 2 ^ (k-t)))


theorem Crosses.mem_cover {k a n : ℕ} (cross : Crosses (3 ^ a) k n) (small : n < 2 ^ k) :
    n ∈ cover k a := by
  obtain ⟨t, j, y, le, path, big, lo, hi⟩ := cross
  refine mem_biUnion.mpr ⟨t, mem_range.mpr (by omega), layers_mem (j := j) ?_ ?_⟩
  · apply Nat.le_log_of_pow_le (by decide)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ t by positivity)
    rw [Nat.mul_left_comm, ← pow_add, Nat.add_sub_of_le le]
    omega
  · have lt : n / 3 ^ j < 2 ^ t := (Nat.div_lt_iff_lt_mul (by positivity)).mpr lo
    have h := path.exception (a := a) (q := 1) (by simpa using lt) (by simpa using big)
    rwa [Nat.mod_eq_of_lt lt] at h

noncomputable def total (k a : ℕ) : ℕ :=
  ∑ t ∈ range (k+1), 2 ^ (k-t) * (residues t a).card

theorem cover_card (k a : ℕ) : (cover k a).card ≤ 6 * total k a := by
  apply card_biUnion_le.trans
  unfold total
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  apply (layers_card _ _).trans
  have le := Nat.pow_log_le_self 3 (show 3 * 2 ^ (k-t) ≠ 0 by positivity)
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 le)).trans
  exact le_of_eq (by ring)

theorem total_succ (k a : ℕ) :
    total (k+1) a = 2 * total k a + (residues (k+1) a).card := by
  unfold total
  rw [sum_range_succ, mul_sum, Nat.sub_self, pow_zero, one_mul]
  congr 1
  apply sum_congr rfl
  intro t ht
  rw [mem_range] at ht
  rw [show k+1-t = k-t+1 by omega, pow_succ', mul_assoc]

theorem total_bound (k a : ℕ) :
    100 ^ k * (total k a * 2 ^ a) ≤ 6 * 309 ^ k := by
  induction k with
  | zero =>
    have r := residue_bound 0 a
    simp [total] at r ⊢
    omega
  | succ k ih =>
    have r := residue_bound (k+1) a
    rw [total_succ, pow_succ, pow_succ]
    rw [pow_succ, pow_succ] at r
    linarith only [r, ih, Nat.zero_le (309 ^ k)]

/-- This counts the union over all choices and all timings of the extra
steps. There is no factor proportional to the clock length. -/
theorem barrier_bound (k a : ℕ) :
    100 ^ k * ((cover k a).card * 2 ^ a) ≤ 36 * 309 ^ k := by
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (cover_card k a))).trans
  linarith only [total_bound k a]

theorem Above.exception {k a n y : ℕ} (h : Above (3 ^ a) k n y) (small : n < 2 ^ k) :
    n ∈ cover k a :=
  (h.crosses (by positivity) small).mem_cover small

end Choices
end ConjectureLab.Collatz
