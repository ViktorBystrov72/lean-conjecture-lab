module

public import ConjectureLab.CollatzRunArrival

/-!
# The narrow terminal interval

A k-step terminal comparison with h even decisions forces R to be at
most 2^h away from 3^h. This uses the actual number of even decisions
in the affine intercept bound.
-/

@[expose] public section
namespace ConjectureLab.Collatz

/-- At fixed odd count the upper bound is attained by putting all the
even steps first. -/
theorem shortcut_even_envelope (k x : Nat) :
    2 ^ k * (orbit shortcut k x + 1) ≤
      3 ^ oddSteps k x * (x + 2 ^ (k - oddSteps k x)) := by
  induction k generalizing x with
  | zero => simp [orbit, oddSteps]
  | succ k ih =>
    let y := shortcut x
    let a := oddSteps k y
    have bound := Nat.mul_le_mul_left 2 (ih y)
    rw [← Nat.mul_assoc, ← Nat.pow_succ', Nat.mul_left_comm 2] at bound
    rw [orbit, oddSteps]
    apply Nat.le_trans bound
    by_cases even : x % 2 = 0
    · have yy : 2 * y = x := by simp [y, shortcut, even]; omega
      simp only [even, ↓reduceIte, Nat.add_zero]
      apply Nat.mul_le_mul_left
      have le : a ≤ k := oddSteps_le _ _
      change 2 * (y + 2 ^ (k - a)) ≤ x + 2 ^ (k + 1 - a)
      rw [show k + 1 - a = k - a + 1 by omega, Nat.pow_succ, Nat.mul_add]
      omega
    · have yy : 2 * y = 3 * x + 1 := by simp [y, shortcut, even]; omega
      simp only [even, ↓reduceIte, Nat.pow_succ 3, Nat.succ_sub_succ_eq_sub, Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      change 2 * (y + 2 ^ (k - a)) ≤ 3 * (x + 2 ^ (k - a))
      have : 0 < 2 ^ (k-a) := Nat.pow_pos (by decide)
      omega

theorem RunTail.width {k h R : Nat} (tail : RunTail k h R) : 3 ^ h ≤ R + 2 ^ h := by
  let n := 2 ^ k - 1
  have run : 2 ^ k ∣ n + 1 := by
    dsimp only [n]
    rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]
    exact Nat.dvd_refl _
  let x := 3 ^ h * n + R
  obtain ⟨count, eq⟩ := (runTail_iff run).mp tail
  have bound := shortcut_even_envelope k x
  change oddSteps k x + h = k at count
  change orbit shortcut k x = _ at eq
  have pow : 3 ^ k = 3 ^ oddSteps k x * 3 ^ h := by rw [← Nat.pow_add, count]
  rw [eq, shortcut_odd_run run, pow, Nat.mul_assoc,
    show k - oddSteps k x = h by omega] at bound
  have le := Nat.le_of_mul_le_mul_left bound (Nat.pow_pos (by decide))
  rw [Nat.mul_add, Nat.mul_one] at le
  dsimp only [x] at le
  omega

/-- This relaxed test retains the part of a run clock that involves
the cut path alone. No terminal word has to be selected. -/
def RunCut (v p u : Nat) : Prop :=
  ∃ h : Nat, oddSteps p u = v + h ∧
    orbit shortcut p u + 1 < 3 ^ h ∧ 3 ^ h ≤ orbit shortcut p u + 2 ^ h

theorem RunCut.unique {v w p u : Nat} (left : RunCut v p u) (right : RunCut w p u) :
    v = w := by
  have third {h : Nat} (lo : orbit shortcut p u + 1 < 3 ^ h)
      (hi : 3 ^ h ≤ orbit shortcut p u + 2 ^ h) : 3 ^ h ≤ 3 * orbit shortcut p u := by
    cases h with
    | zero => simp at lo
    | succ h =>
      rw [Nat.pow_succ, Nat.pow_succ] at hi
      rw [Nat.pow_succ]
      have := Nat.pow_le_pow_left (show 2 ≤ 3 by decide) h
      omega
  obtain ⟨h, hc, hlo, hhi⟩ := left
  obtain ⟨j, jc, jlo, jhi⟩ := right
  have notLess {i m : Nat} (low : orbit shortcut p u + 1 < 3 ^ i)
      (high : 3 ^ m ≤ 3 * orbit shortcut p u) : m ≤ i := by
    by_cases le : i + 1 ≤ m
    · have h := Nat.pow_le_pow_right (show 0 < 3 by decide) le
      rw [Nat.pow_succ] at h
      omega
    · omega
  have := notLess hlo (third jlo jhi)
  have := notLess jlo (third hlo hhi)
  omega


theorem shortcut_count_lower (p u : Nat) :
    3 ^ oddSteps p u * (u + 1) ≤ 2 ^ p * (orbit shortcut p u + 1) := by
  induction p generalizing u with
  | zero => simp [orbit, oddSteps]
  | succ p ih =>
    have le := ih (shortcut u)
    rw [orbit, oddSteps, Nat.pow_add, Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm _ 2,
      Nat.mul_assoc 2]
    apply Nat.le_trans _ (Nat.mul_le_mul_left 2 le)
    rw [Nat.mul_left_comm 2]
    apply Nat.mul_le_mul_left
    rw [shortcut]
    split <;> simp only [Nat.pow_zero, Nat.pow_one, Nat.one_mul] <;> omega

/-- The low start is strictly less than the available binary/ternary
ratio. Even after adding one the bound still holds. -/
theorem RunCut.short {v p u : Nat} (cut : RunCut v p u) :
    3 ^ v * (u + 1) < 2 ^ p := by
  obtain ⟨h, count, low, _⟩ := cut
  have lower := shortcut_count_lower p u
  rw [count, Nat.add_comm v, Nat.pow_add, Nat.mul_assoc] at lower
  have lt := Nat.lt_of_le_of_lt lower (Nat.mul_lt_mul_of_pos_left low (Nat.pow_pos (by decide)))
  rw [Nat.mul_comm (2 ^ p)] at lt
  exact Nat.lt_of_mul_lt_mul_left lt

/-- A bound on the entire time difference bounds the low start and
both clocks. The exponent v is positive here. -/
theorem RunArrival.cut_below {v k L B : Nat} (hit : RunArrival v k L)
    (pos : 0 < v) (early : 2 ^ L ≤ 3 ^ v * B) :
    ∃ u p : Nat, u < B ∧ p ≤ L ∧ RunCut v p u ∧ 2 ^ p ≤ 3 ^ v * B := by
  obtain ⟨p, j, u, h, R, time, _, count, land, gap, tail, _⟩ := run_clock_cut pos hit
  have cut : RunCut v p u := ⟨h, count, land.symm ▸ gap, land.symm ▸ tail.width⟩
  have ratio := Nat.le_trans
    (Nat.pow_le_pow_right (show 0 < 2 by decide) (show p ≤ L by omega)) early
  have := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le cut.short ratio)
  exact ⟨u, p, by omega, by omega, cut, ratio⟩

end ConjectureLab.Collatz
