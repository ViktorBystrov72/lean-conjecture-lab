module

public import ConjectureLab.CollatzCoreCounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Fixed leading blocks in ordinary Collatz orbits

At binary order k, the starts from which a prescribed leading block
is absent have a bounded number of odd decisions in the first k
shortcut steps. The bound depends only on the prescribed block.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Choices
open Finset

theorem head_of_suffix {n k j m : ℕ} (hj : j ≤ oddSteps k n) (i : ℕ)
    (e : orbit shortcut k n / (2^i * 3^j) = m) : Head n m := by
  obtain ⟨p, t, len, odd⟩ := oddSteps_suffix hj
  have d := (shortcut_digit_split t (orbit shortcut p n)).2.2
  rw [odd, ← shortcut_orbit_add, ← len] at d
  rw [Nat.mul_comm, ← Nat.div_div_eq_div_mul, ← d, Nat.div_div_eq_div_mul, ← pow_add] at e
  exact ⟨_, _, e⟩

theorem head_threshold (m : ℕ) :
    ∃ K : ℕ, ∀ n k : ℕ, 2 ^ k ≤ n → K < oddSteps k n → Head n m := by
  rcases Nat.eq_zero_or_pos m with rfl | pos
  · exact ⟨0, fun n _ _ _ => ⟨0, n, Nat.div_eq_of_lt Nat.lt_two_pow_self⟩⟩
  obtain ⟨N, K, avail⟩ := smooth_prefix_bounded m pos
  refine ⟨max N K, fun n k low odd => ?_⟩
  have big : 3 ^ oddSteps k n ≤ orbit shortcut k n := by
    have d := (shortcut_digit_split k n).2.2
    have le : 1 ≤ n / 2^k := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa)
    rw [d, Nat.le_div_iff_mul_le (by positivity), one_mul] at le
    exact le
  have hi : N ≤ 3 ^ oddSteps k n := by
    exact le_trans (show N ≤ 2 ^ N from Nat.lt_two_pow_self.le)
      ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans
        (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨i, j, jle, eq⟩ := avail _ (hi.trans big)
  exact head_of_suffix (by omega) i eq

def few (k a : ℕ) : Finset ℕ := (range (2^k)).filter (fun n => oddSteps k n ≤ a)

private theorem parity_pair (k x : ℕ) :
    (oddSteps (k+1) x = oddSteps k x ∧
      oddSteps (k+1) (2^k+x) = oddSteps k x + 1) ∨
    (oddSteps (k+1) x = oddSteps k x + 1 ∧
      oddSteps (k+1) (2^k+x) = oddSteps k x) := by
  have h : 3 ^ oddSteps k x % 2 = 1 := by rw [Nat.pow_mod]; simp
  rw [oddSteps_add k 1, oddSteps_add k 1, ← Nat.mul_one (2 ^ k),
    oddSteps_affine, orbit_shortcut_affine, Nat.mul_one (3 ^ _)]
  simp only [oddSteps, Nat.zero_add]
  split <;> split <;> omega

private theorem few_write (k a : ℕ) :
    (few k a).card = ∑ n ∈ range (2^k), if oddSteps k n ≤ a then 1 else 0 := by
  rw [← sum_filter]
  simp [few]

theorem few_zero (k : ℕ) : (few k 0).card = 1 := by
  induction k with
  | zero => simp [few, oddSteps]
  | succ k ih =>
    refine Eq.trans ?_ ih
    rw [few_write, few_write, pow_succ, Nat.mul_two, sum_range_add, ← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    rcases parity_pair k n with ⟨p, q⟩ | ⟨p, q⟩ <;> simp [p, q]

theorem few_step (k a : ℕ) :
    (few (k+1) (a+1)).card = (few k (a+1)).card + (few k a).card := by
  rw [few_write, few_write, few_write, pow_succ, Nat.mul_two, sum_range_add,
    ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  rcases parity_pair k n with ⟨p, q⟩ | ⟨p, q⟩ <;> rw [p, q] <;> simp only [Nat.add_le_add_iff_right]
  omega

theorem few_bound (k a : ℕ) : (few k a).card ≤ (k+1)^a := by
  induction k generalizing a with
  | zero => simp [few, oddSteps]
  | succ k ih =>
    cases a with
    | zero => simp [few_zero]
    | succ a =>
      rw [few_step]
      apply (Nat.add_le_add (ih _) (ih _)).trans
      rw [pow_succ, ← Nat.mul_succ, pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

/-- Uniform polynomial bound in the binary order k. Here only true
shortcut steps may precede the final block of binary deletions. -/
theorem missed_heads (m : ℕ) :
    ∃ K : ℕ, ∀ k, (shell (fun n => ¬ Head n m) k).card ≤ (k+1)^K := by
  obtain ⟨K, cut⟩ := head_threshold m
  refine ⟨K, fun k => ?_⟩
  have lo (n : ℕ) (hn : n ∈ shell (fun x => ¬ Head x m) k) : 2^k ≤ n := by
    obtain ⟨pos, log, _⟩ := mem_shell.mp hn
    rw [← log]
    exact Nat.pow_log_le_self 2 pos.ne'
  apply le_trans _ (few_bound k K)
  apply card_le_card_of_injOn (fun n => n-2^k)
  · intro n hn
    obtain ⟨_, log, miss⟩ := mem_shell.mp hn
    have lower := lo n hn
    have upper := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    rw [log, pow_succ] at upper
    change n-2^k ∈ few k K
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    have eq := oddSteps_affine k 1 (n-2^k)
    rw [mul_one, Nat.add_sub_of_le lower] at eq
    rw [← eq]
    exact le_of_not_gt fun many => miss (cut n k lower many)
  · intro n hn x hx eq
    have := lo n hn
    have := lo x hx
    dsimp only at eq
    omega

end Choices
end ConjectureLab.Collatz
