module

public import ConjectureLab.CollatzPalindromeRank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Every shortest obstruction has a record length and is a palindrome
-/

@[expose] public section
namespace ConjectureLab.Collatz.Palindrome

open Filter Finset LeadTrit Real LogTwoThree

noncomputable section

variable {x y t d s i j k m n q : ℕ}

/-- Drift reaches log 3, but no shorter subword of these q positions does. -/
structure Minimal (q x : ℕ) : Prop where
  high : log 3 ≤ drift q x
  short : ∀ i t, i+t ≤ q → t < q → drift t (orbit shortcut i x) < log 3

def Record (q : ℕ) : Prop := 0 < q ∧ ∀ i, 0 < i → i < q → residue q < residue i

theorem Minimal.long (h : Minimal q x) : 1 < q := by
  have a := h.high
  have u := log_pos (by norm_num : (1:ℝ) < 3)
  have v := log_lt_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) < 3)
  by_contra! e
  rcases (show q = 0 ∨ q = 1 by omega) with rfl|rfl
  · simp [drift,count] at a
    linarith
  rw [drift] at a
  have b : (count 1 x:ℝ) ≤ 1 := by exact_mod_cast count_le 1 x
  rw [Nat.cast_one] at a
  linarith only [a,v,mul_le_mul_of_nonneg_right b u.le]

theorem Minimal.split (h : Minimal q x) (a : 0 < i) (b : i < q) :
    rank i = ones i x ∧ rank (q-i) = ones (q-i) (orbit shortcut i x) ∧
    drift q x < 2*log 3 := by
  have u : drift i x < log 3 := h.short 0 i (by omega) b
  have v := h.short i (q-i) (by omega) (by omega)
  have r := drift_add i (q-i) x
  rw [Nat.add_sub_of_le b.le] at r
  have g := h.high
  rw [rank_iff,rank_iff,← by_ones,← by_ones]
  exact ⟨⟨by linarith only [g,r,v],u⟩,⟨by linarith only [g,r,u],v⟩,
    by linarith only [r,u,v]⟩

theorem Minimal.total (h : Minimal q x) : rank q = ones q x + 1 :=
  rank_add_one h.high (h.split (by decide : 0 < 1) h.long).2.2

theorem Minimal.prefix (h : Minimal q x) (a : i < q) : rank i = ones i x := by
  rcases Nat.eq_zero_or_pos i with rfl|l
  · simp [rank,ones]
  exact (h.split l a).1

theorem Minimal.drift (h : Minimal q x) :
    LeadTrit.drift q x = log 3 + residue q := by
  rw [by_ones,residue,h.total,diff,diff,Nat.cast_add,Nat.cast_one]
  ring

theorem Minimal.record (h : Minimal q x) : Record q := by
  refine ⟨(by have := h.long; omega),fun i a b => ?_⟩
  have w := drift_add i (q-i) x
  rw [Nat.add_sub_of_le b.le,h.drift,by_ones i,← h.prefix b] at w
  change log 3 + residue q = residue i + _ at w
  linarith only [w,h.short i (q-i) (by omega) (by omega)]

theorem Minimal.suffix (h : Minimal q x) (l : i < q) :
    rank i = ones i (orbit shortcut (q-i) x) := by
  rcases Nat.eq_zero_or_pos i with rfl|u
  · simp [rank,ones]
  have w := (h.split (by omega : 0 < q-i) (by omega)).2.1
  rwa [Nat.sub_sub_self l.le] at w

theorem Minimal.mirror (h : Minimal q x) (l : i < q) :
    bit (orbit shortcut i x) = bit (orbit shortcut (q-1-i) x) := by
  have f (r : ℕ) (a : r ≤ q) : ones r x + ones (q-r) x = ones q x := by
    rcases a.eq_or_lt with rfl|b
    · simp [ones]
    have u := ones_add (q-r) r x
    rw [Nat.sub_add_cancel b.le,← h.suffix b,h.prefix b] at u
    omega
  have u := f i l.le
  have v := f (i+1) l
  have j := ones_step (q-1-i) x
  rw [show q-1-i+1 = q-i by omega] at j
  rw [show q-(i+1) = q-1-i by omega] at v
  have w := ones_step i x
  omega

end
end ConjectureLab.Collatz.Palindrome
