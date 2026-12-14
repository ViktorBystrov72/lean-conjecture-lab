module

public import ConjectureLab.CollatzDelayCrossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A monotone update for the unknown odd count
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ResidueBounds

noncomputable section

open Finset Filter Partners Savings InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

/-- Candidate shortcut count for a proposed number of odd inputs. -/
def slot (x d : ℕ) := Nat.clog 2 (x*3^d)

def update (x d : ℕ) := oddSteps (slot x d) x

def guesses (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => update x (guesses x n)

theorem slot_le : slot x d ≤ s ↔ x*3^d ≤ 2^s :=
  Nat.clog_le_iff_le_pow (by decide : 1 < 2)

theorem slot_lower (x d : ℕ) : x*3^d ≤ 2^slot x d :=
  slot_le.mp le_rfl

theorem slot_unique (l : x*3^d ≤ 2^t) (u : 2^t < 2*(x*3^d)) : slot x d = t := by
  have v := slot_le.mpr l
  apply le_antisymm v
  by_contra! h
  have b := Nat.pow_le_pow_right (by decide : 0 < 2) (show slot x d+1 ≤ t from h)
  rw [pow_succ'] at b
  exact u.not_ge ((Nat.mul_le_mul_left 2 (slot_lower x d)).trans b)

theorem slot_upper (p : 0 < x) (d : ℕ) : 2^slot x d < 2*(x*3^d) := by
  rcases eq_or_ne (slot x d) 0 with h|h
  · have a : 0 < x*3^d := by positivity
    rw [h,pow_zero]
    omega
  have a := Nat.pow_lt_of_lt_clog (b:=2) (x:=x*3^d)
    (show slot x d-1 < slot x d by omega)
  have b := Nat.mul_lt_mul_of_pos_left a (by decide : 0 < 2)
  rwa [← pow_succ',Nat.sub_add_cancel (by omega)] at b

theorem slot_strict (p : 0 < x) : StrictMono (slot x) := by
  apply strictMono_nat_of_lt_succ
  intro n
  apply (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
  rw [pow_succ,← mul_assoc]
  exact (slot_upper p n).trans_le (by omega)

theorem slot_shift (x d j : ℕ) : slot x (d+j) ≤ slot x d+2*j := by
  rw [slot_le,pow_add,pow_add,← mul_assoc,pow_mul]
  exact Nat.mul_le_mul (slot_lower _ _) (Nat.pow_le_pow_left (by decide) _)

theorem update_mono (x : ℕ) : Monotone (update x) := by
  intro a b h
  exact oddSteps_mono (Nat.clog_mono_right 2
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 3) h))) _

theorem guesses_mono (x : ℕ) : Monotone (guesses x) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact update_mono x ih

theorem guesses_le (w : update x d ≤ d) (n : ℕ) : guesses x n ≤ d := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact (update_mono x ih).trans w

theorem fixed_after (w : update x d ≤ d) : update x (guesses x d) = guesses x d := by
  by_contra he
  have h : ∀ n ≤ d+1, n ≤ guesses x n := by
    intro n
    induction n with
    | zero => exact fun _ => Nat.zero_le _
    | succ n ih =>
      intro l
      have a := guesses_mono x (Nat.le_succ n)
      have g : guesses x n ≠ guesses x (n+1) := by
        intro e
        have f (k : ℕ) : guesses x (n+k) = guesses x n := by
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [← Nat.add_assoc,guesses,ih]
            exact e.symm
        have z := f (d-n)
        rw [Nat.add_sub_of_le (by omega)] at z
        exact he (by rw [z]; exact e.symm)
      exact (ih (by omega)).trans_lt (a.lt_of_ne g)
  exact Nat.not_succ_le_self d ((h _ le_rfl).trans (guesses_le w _))

theorem guesses_stable (w : update x d ≤ d) (l : d ≤ n) : guesses x n = guesses x d := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  induction j with
  | zero => rfl
  | succ j ih => rw [← Nat.add_assoc,guesses,ih (by omega),fixed_after w]

theorem guesses_grow (u : ∀ d, d < update x d) (n : ℕ) : n ≤ guesses x n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact ih.trans_lt (u _)

end
end ResidueBounds
end ConjectureLab.Collatz
