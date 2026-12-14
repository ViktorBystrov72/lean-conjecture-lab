module

public import ConjectureLab.CollatzWheelCounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Discrepancy less than two in every angular interval

Use the occupied rank just below the upper cut and the first
unoccupied rank at the lower cut. The same inequality with
the cuts exchanged controls the opposite sign.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace RecordWheel
open Finset

noncomputable section

open Choices Cuts Partners Savings Markers Separation Tally Transitions Itinerary ReturnRotation


variable {X T : ℕ → ℕ} {p u n w i j : ℕ} {a b : ℝ}

def remainderAt (X T : ℕ → ℕ) (n : ℕ) (r : ℝ) :=
  (cut X T n r:ℝ) - n*r

theorem Listing.left (l : Listing X p u n w T) (z : 0 ≤ b) :
    remainderAt X T n b ≤ 0 ∨ ∃ i < n, remainderAt X T n b ≤ 1-error X T n w i := by
  rcases Nat.eq_zero_or_pos (cut X T n b) with e|pos
  · left
    rw [remainderAt,e,Nat.cast_zero]
    exact sub_nonpos.mpr (mul_nonneg (Nat.cast_nonneg n) z)
  · right
    have lo := Nat.sub_lt pos (show 0 < 1 by decide)
    obtain ⟨i,lt,k⟩ := l.full (lo.trans_le (cut_le X T n b))
    have y : reading X T i ≤ b := (l.rank_test lt).mpr (k.trans_lt lo)
    refine ⟨i,lt,?_⟩
    rw [remainderAt,error,k,Nat.cast_sub pos,Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_left y (Nat.cast_nonneg n)]

theorem Listing.right (l : Listing X p u n w T) (z : a ≤ 1) :
    0 ≤ remainderAt X T n a ∨ ∃ i < n, -error X T n w i < remainderAt X T n a := by
  rcases lt_or_eq_of_le (cut_le X T n a) with lt|e
  · right
    obtain ⟨i,v,k⟩ := l.full lt
    have y : a < reading X T i := lt_of_not_ge (fun le => ((l.rank_test v).mp le).ne k)
    refine ⟨i,v,?_⟩
    rw [remainderAt,error,k]
    linarith only [mul_lt_mul_of_pos_left y (show (0:ℝ)<n by exact_mod_cast l.rules.pos)]
  · left
    rw [remainderAt,e]
    exact sub_nonneg.mpr (mul_le_of_le_one_right (Nat.cast_nonneg n) z)

theorem Listing.upper (l : Listing X p u n w T) (s : Sharp p u) (z : 0 ≤ b) (r : a ≤ 1) :
    remainderAt X T n b - remainderAt X T n a < 2 := by
  rcases l.left z with k|⟨i,hi,k⟩ <;> rcases l.right r with e|⟨j,hj,e⟩
  · linarith only [k,e]
  · linarith only [k,e,(l.error_range s hj).2]
  · linarith only [k,e,(l.error_range s hi).1]
  · linarith only [k,e,l.error_gap s hj hi]

theorem Listing.interval (l : Listing X p u n w T) (s : Sharp p u)
    (r : 0 ≤ a) (t : a ≤ 1) (z : 0 ≤ b) (v : b ≤ 1) :
    |(cut X T n b:ℝ)-cut X T n a-n*(b-a)| < 2 := by
  have f := l.upper s z t
  have g := l.upper s r v
  unfold remainderAt at f g
  rw [abs_lt]
  constructor <;> linarith only [f,g]

theorem Listing.cut_zero (l : Listing X p u n w T) : cut X T n 0 = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro pos
  have h := (l.rank_test (i := 0) l.rules.pos).mpr (by simpa [slot] using pos)
  exact (bounds (l.spec 0 l.rules.pos.le).2.1).1.not_ge h

theorem Listing.estimate (l : Listing X p u n w T) (s : Sharp p u)
    (r : 0 ≤ b) (t : b ≤ 1) : |(cut X T n b:ℝ)-n*b| < 2 := by
  simpa only [l.cut_zero,Nat.cast_zero,sub_zero] using l.interval s le_rfl zero_le_one r t

end
end RecordWheel
end ConjectureLab.Collatz
