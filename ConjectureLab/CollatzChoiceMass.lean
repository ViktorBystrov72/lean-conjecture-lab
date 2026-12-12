module

public import ConjectureLab.CollatzChoicePacking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import ConjectureLab.CollatzEscape

/-!
# Uniform reciprocal cost for paths and cycle packings

The number of vertices in a shell saves a power even if one successor
is missing. Summing the estimates charges each distinct vertex just once.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Choices
open Finset

noncomputable def packRate : ℝ := 719 / 720

noncomputable def tailCost (k : ℕ) : ℝ :=
  720 * (12*k + 8788) * packRate^k

theorem packRate_pos : 0 < packRate := by norm_num [packRate]
theorem packRate_lt : packRate < 1 := by norm_num [packRate]

theorem tailCost_pos (k : ℕ) : 0 < tailCost k := by
  have := packRate_pos
  unfold tailCost
  positivity

theorem tailCost_succ (k : ℕ) :
    (12*(k : ℝ)+160)*packRate^k + tailCost (k+1) = tailCost k := by
  unfold tailCost packRate
  push_cast
  rw [pow_succ]
  ring

theorem tailCost_tends : Filter.Tendsto tailCost Filter.atTop (nhds 0) := by
  have z := tendsto_pow_atTop_nhds_zero_of_lt_one packRate_pos.le packRate_lt
  have n := tendsto_self_mul_const_pow_of_lt_one packRate_pos.le packRate_lt
  have h := (n.const_mul 8640).add (z.const_mul 6327360)
  norm_num at h
  apply h.congr'
  exact Filter.Eventually.of_forall fun k => by unfold tailCost; ring

theorem Packing.shell_size {S : Set ℕ} {ends : Finset ℕ} {f : ℕ → ℕ}
    (h : Packing S ends f) (last : ends.card ≤ 1) {s : Finset ℕ} (sub : ↑s ⊆ S)
    {k : ℕ} (hi : ∀ x ∈ s, x < 2^(k+1)) :
    (s.card : ℝ) ≤ ((12*(k : ℝ)+160)*packRate^k)*2^k := by
  have first := h.power_bound sub hi
  have rem : 720^(k+1)*((3*(k+1)+1)*ends.card) ≤
      1438^(k+1)*(3*(k+1)+1) := by
    apply Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
    simpa using Nat.mul_le_mul_left (3*(k+1)+1) last
  have whole : 720^(k+1)*s.card ≤ (6*k+80)*1438^(k+1) := by linarith only [first, rem]
  have real : (720 : ℝ)^(k+1)*s.card ≤ (6*k+80 : ℝ)*1438^(k+1) := by exact_mod_cast whole
  calc
    _ ≤ (6*(k : ℝ)+80)*(1438/720)^(k+1) := by
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
      exact real
    _ ≤ (6*(k : ℝ)+80)*(1438/720)^k * 2 := by
      rw [pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    _ = _ := by
      unfold packRate
      rw [show (1438/720 : ℝ) = 719/720*2 by norm_num, mul_pow]
      ring

theorem Packing.shell_cost {S : Set ℕ} {ends : Finset ℕ} {f : ℕ → ℕ}
    (h : Packing S ends f) (last : ends.card ≤ 1) {s : Finset ℕ} (sub : ↑s ⊆ S)
    {k : ℕ} (lo : ∀ x ∈ s, 2^k ≤ x) (hi : ∀ x ∈ s, x < 2^(k+1)) :
    ∑ x ∈ s, 1 / ((x : ℝ)+1) ≤ (12*(k : ℝ)+160)*packRate^k := by
  calc
    _ ≤ ∑ _x ∈ s, (1 : ℝ) / 2^k := by
      apply sum_le_sum
      intro x hx
      have le : (2 : ℝ)^k ≤ x := by exact_mod_cast lo x hx
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    _ = (s.card : ℝ) / 2^k := by simp [div_eq_mul_inv]
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (h.shell_size last sub hi)

private theorem Packing.cost_window {S : Set ℕ} {ends : Finset ℕ} {f : ℕ → ℕ}
    (h : Packing S ends f) (last : ends.card ≤ 1) (r k : ℕ) (s : Finset ℕ) (sub : ↑s ⊆ S)
    (lo : ∀ x ∈ s, 2^k ≤ x) (hi : ∀ x ∈ s, x < 2^(k+r)) :
    ∑ x ∈ s, 1 / ((x : ℝ)+1) ≤ tailCost k := by
  induction r generalizing k s with
  | zero =>
    have empty : s = ∅ :=
      eq_empty_of_forall_notMem fun x hx => (not_lt_of_ge (lo x hx)) (hi x hx)
    rw [empty, sum_empty]
    exact (tailCost_pos _).le
  | succ r ih =>
    let p := fun x => x < 2^(k+1)
    rw [← sum_filter_add_sum_filter_not s p, ← tailCost_succ]
    apply add_le_add
    · exact h.shell_cost last (fun _ hx => sub (mem_filter.mp hx).1)
        (fun x hx => lo x (mem_filter.mp hx).1) (fun _ hx => (mem_filter.mp hx).2)
    · exact ih (k+1) _ (fun _ hx => sub (mem_filter.mp hx).1)
        (fun _ hx => not_lt.mp (mem_filter.mp hx).2)
        (fun x hx => by rw [show k+1+r = k+(r+1) by omega]; exact hi x (mem_filter.mp hx).1)

/-- No upper bound on the length of the paths or the heights visited. -/
theorem Packing.cost {S : Set ℕ} {ends : Finset ℕ} {f : ℕ → ℕ}
    (h : Packing S ends f) (last : ends.card ≤ 1) {s : Finset ℕ} (sub : ↑s ⊆ S)
    {k : ℕ} (lo : ∀ x ∈ s, 2^k ≤ x) :
    ∑ x ∈ s, 1 / ((x : ℝ)+1) ≤ tailCost k := by
  apply h.cost_window last (s.sup id) k s sub lo
  intro x hx
  have le : x ≤ s.sup id := le_sup (f := id) hx
  exact Nat.lt_of_le_of_lt (le.trans (Nat.le_add_left _ _)) Nat.lt_two_pow_self

end Choices
end ConjectureLab.Collatz
