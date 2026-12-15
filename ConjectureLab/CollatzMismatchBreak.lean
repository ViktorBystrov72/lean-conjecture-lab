module

public import ConjectureLab.CollatzMismatchCross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first failure of the common leading-digit word
-/

@[expose] public section
namespace ConjectureLab.Collatz.Mismatch

open Filter Finset LeadTrit Real Periods RecordSteps
open Palindrome (rank residue ones)

noncomputable section

variable {x y t d s i j k m n p q u v r w : ℕ}

/-- The first t prefixes agree with the rotation through t-1.
The t-th prefix crosses the upper boundary. -/
structure Break (t x : ℕ) : Prop where
  high : log 3 ≤ drift t x
  before : ∀ i < t, 0 ≤ drift i x ∧ drift i x < log 3

theorem Schedule.stop (h : Schedule n p u q v) (o : x%2=1) (a : x ≤ n)
    (f : Peak x p r) :
    ∃ t, r < t ∧ t ≤ p ∧ Break t (2^r*x) := by
  classical
  have z : ∃ i, log 3 ≤ drift i (2^r*x) := ⟨p,h.cross o a f⟩
  have c := Nat.find_spec z
  have l : r < Nat.find z := lt_of_not_ge (fun w =>
    (f.prefix (by omega) w).2.not_ge c)
  refine ⟨_,l,Nat.find_min' z (h.cross o a f),c,fun i b => ?_⟩
  rcases le_or_gt i r with e|e
  · exact f.prefix (by omega) e
  exact ⟨(good h.pair.recd).le.trans (h.after o a f e).le,lt_of_not_ge (Nat.find_min z b)⟩

theorem Break.pos (h : Break t x) : 0 < t := by
  by_contra! l
  have a := h.high
  rw [Nat.eq_zero_of_le_zero l] at a
  simp [drift,count] at a
  exact (log_pos (by norm_num : (1:ℝ)<3)).not_ge a

theorem Break.prefix (h : Break t x) (l : i < t) : rank i = ones i x := by
  rw [Palindrome.rank_iff,← Palindrome.by_ones]
  exact h.before i l

theorem Break.last (h : Break t x) : rank t = ones t x+1 := by
  apply Palindrome.rank_add_one h.high
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.pos.ne'
  have a := (h.before j (by omega)).2
  have v := Palindrome.ones_step j x
  have b : (ones j x:ℝ) ≤ ones (j+1) x := by
    exact_mod_cast (show ones j x ≤ ones (j+1) x by
      have := bit_cases (orbit shortcut j x); omega)
  rw [Palindrome.by_ones,LogTwoThree.diff] at a ⊢
  rw [Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one]
  linarith only [a,mul_le_mul_of_nonneg_right b (log_nonneg (by norm_num : (1:ℝ)≤3)),
    log_lt_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)<3)]

theorem Break.drift_eq (h : Break t x) : drift t x = log 3 + residue t := by
  rw [Palindrome.by_ones,Palindrome.residue,h.last,LogTwoThree.diff,
    LogTwoThree.diff,Nat.cast_add,Nat.cast_one]
  ring

end
end ConjectureLab.Collatz.Mismatch
