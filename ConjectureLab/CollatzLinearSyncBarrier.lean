module

public import ConjectureLab.CollatzLinearSyncTie
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paying for a forced merger by losing one row
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearSync

open Finset Partners Real Synchronization Tilt
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W D J M : ℕ}

variable {G : ℕ} {S A : Finset Row} {R : Row}

def half (n : ℕ) : ℕ := 10^21*n
def steps (n : ℕ) : ℕ := half n+n
def allowance (J : ℕ) : ℕ := 10^12*J^2
def bill (J : ℕ) : ℕ := 10^16*J^2

def bar (J n k : ℕ) (S : Finset Row) : ℝ :=
  (k:ℝ)+(allowance J:ℝ)*S.card-half n

theorem bar_le (n J k : ℕ) (h : A.card ≤ S.card) :
    bar J n (k+1) A ≤ bar J n k S+1 := by
  have l : (A.card:ℝ) ≤ S.card := Nat.cast_le.mpr h
  rw [bar,bar,Nat.cast_succ]
  linarith only [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) (allowance J))]

theorem bar_drop (n J k : ℕ) (h : A.card < S.card) :
    bar J n (k+1) A + allowance J ≤ bar J n k S+1 := by
  have l : (A.card:ℝ)+1 ≤ S.card := by exact_mod_cast h
  rw [bar,bar,Nat.cast_succ]
  linarith only [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) (allowance J))]

theorem bar_last (n J : ℕ) (S : Finset Row) : (n:ℝ) ≤ bar J n (steps n) S := by
  rw [bar,steps,Nat.cast_add]
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (allowance J))
    (Nat.cast_nonneg (α := ℝ) S.card)]

theorem smaller (a : R ∈ S) (f : act S t z ⊆ act (S.erase R) t z) :
    (act S t z).card < S.card := by
  have h := (card_le_card f).trans (act_size _ _ _)
  rw [card_erase_of_mem a] at h
  have := card_pos.mpr (show S.Nonempty from ⟨R,a⟩)
  omega

theorem allowance_bound (a : 1 ≤ J) :
    ((duration J:ℝ)+1)*(10000000*J)+1 ≤ allowance J := by
  have u : (1:ℝ) ≤ J := by exact_mod_cast a
  unfold duration allowance
  push_cast
  linarith only [u,mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) J)]

theorem bill_bound (a : 1 ≤ J) :
    1000000000000000*(J:ℝ)^2+102 ≤ bill J := by
  have u : (1:ℝ) ≤ J := by exact_mod_cast a
  unfold bill
  push_cast
  linarith only [one_le_pow₀ u (n := 2)]

end
end ConjectureLab.Collatz.LinearSync
