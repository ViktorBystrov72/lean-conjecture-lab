module

public import ConjectureLab.CollatzTritReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting leading ones against powers of two and three
-/

@[expose] public section
namespace ConjectureLab.Collatz.Palindrome

open Filter Finset LeadTrit Real LogTwoThree

noncomputable section

variable {x y t d s i j k m n q : ℕ}

def ones (t x : ℕ) : ℕ := t - count t x

def rank (t : ℕ) : ℕ := Nat.log 3 (2^t)

def residue (t : ℕ) : ℝ := diff t (rank t)

theorem ones_sum (t x : ℕ) : ones t x + count t x = t :=
  Nat.sub_add_cancel (count_le t x)

theorem ones_step (t x : ℕ) : ones (t+1) x + bit (orbit shortcut t x) = ones t x + 1 := by
  have a := ones_sum t x
  have b := ones_sum (t+1) x
  rw [count,sum_range_succ] at b
  rw [count] at a
  omega

theorem ones_add (s t x : ℕ) : ones (s+t) x = ones s x + ones t (orbit shortcut s x) := by
  have e : count (s+t) x = count s x + count t (orbit shortcut s x) := by
    simp only [count,sum_range_add,shortcut_orbit_add]
  have a := ones_sum (s+t) x
  have b := ones_sum s x
  have c := ones_sum t (orbit shortcut s x)
  omega

theorem by_ones (t x : ℕ) : drift t x = diff t (ones t x) := by
  rw [drift,diff,ones,Nat.cast_sub (count_le t x)]
  ring

theorem rank_iff : rank t = d ↔ 0 ≤ diff t d ∧ diff t d < log 3 := by
  have a : rank t = d ↔ (3:ℝ)^d ≤ 2^t ∧ (2:ℝ)^t < 3^(d+1) := by
    constructor
    · rintro rfl
      exact ⟨by exact_mod_cast Nat.pow_log_le_self 3 (by positivity : (2:ℕ)^t ≠ 0),
        by exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 3) (2^t)⟩
    rintro ⟨u,v⟩
    exact Nat.log_eq_of_pow_le_of_lt_pow (by exact_mod_cast u) (by exact_mod_cast v)
  rw [a,← log_le_log_iff (by positivity) (by positivity),
    ← log_lt_log_iff (by positivity) (by positivity),log_pow,log_pow,log_pow,diff,Nat.cast_add,
    Nat.cast_one,add_mul,one_mul]
  constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith only [u,v]

theorem residue_bounds (l : 0 < t) : 0 < residue t ∧ residue t < log 3 := by
  obtain ⟨u,v⟩ := (rank_iff (t:=t)).mp rfl
  refine ⟨lt_of_le_of_ne u (fun e => ?_),v⟩
  unfold residue at e
  have z := uniform_bound l (rank t)
  rw [← e,abs_zero,mul_zero] at z
  norm_num at z

theorem rank_add_one (e : log 3 ≤ drift t x) (a : drift t x < 2*log 3) :
    rank t = ones t x + 1 := by
  rw [rank_iff,diff,Nat.cast_add,Nat.cast_one]
  rw [by_ones,diff] at e a
  constructor <;> linarith only [e,a]

end
end ConjectureLab.Collatz.Palindrome
