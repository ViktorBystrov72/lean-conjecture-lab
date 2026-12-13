module

public import ConjectureLab.CollatzItineraryRealization
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Bounded gaps between prescribed leading ternary words

Truncate a large input into a fixed interval before applying the
smooth prefix lemma. This bounds the number of binary deletions.
One extra ternary digit absorbs the shortcut error.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Itinerary
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions

variable {x a t z N : ℕ}

theorem truncate_input (p : 0 < N) (l : 3^a*N ≤ x) :
    ∃ b ≥ a, N ≤ x/3^b ∧ x/3^b < 3*N := by
  let b := Nat.log 3 (x/N)
  have k : 3^a ≤ x/N := (Nat.le_div_iff_mul_le p).mpr l
  have pos : x/N ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) k)
  have le : 3^b ≤ x/N := Nat.pow_log_le_self 3 pos
  have lt : x/N < 3^(b+1) := Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨b,(Nat.le_log_iff_pow_le (by decide) pos).mpr k,?_,?_⟩
  · apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le p).mp le
  · apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    rw [pow_succ] at lt
    convert (Nat.div_lt_iff_lt_mul p).mp lt using 1
    ring

theorem prefix_lift (head : x/(2^t*3^a)=3*z+1) (big : t ≤ a) :
    path x t / 3^(oddSteps t x+a+1)=z := by
  have lo := (Nat.le_div_iff_mul_le (by positivity)).mp head.ge
  have hi := (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_of_le head.le)
  obtain ⟨low,top⟩ := shortcut_envelope t x
  let d := oddSteps t x
  have sl : 3^t ≤ 2^t*(3^d*3^a) := by
    exact (Nat.pow_le_pow_right (by decide) big).trans
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_left _ (by positivity)))
  have l : z*3^(d+a+1) ≤ path x t := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos t)
    rw [pow_succ,pow_add]
    change 3^d*x ≤ 2^t*path x t at low
    nlinarith only [low,Nat.mul_le_mul_left (3^d) lo,sl,Nat.zero_le (3^t)]
  have r : path x t < (z+1)*3^(d+a+1) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^t)
    rw [pow_succ,pow_add]
    change 2^t*(path x t+1) ≤ 3^d*x+3^t at top
    nlinarith only [top,Nat.mul_lt_mul_of_pos_left hi (by positivity : 0 < 3^d),
      sl,Nat.zero_le (2^t)]
  exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr r))
    ((Nat.le_div_iff_mul_le (by positivity)).mpr l)

/-- The time bound is independent of the requested minimum depth. -/
theorem bounded_head (z : ℕ) : ∃ K : ℕ, ∀ A : ℕ, ∃ B : ℕ, ∀ x ≥ B,
    ∃ t ≤ K, ∃ b ≥ A, path x t / 3^b=z := by
  obtain ⟨H,f⟩ := smooth_prefix (3*z+1) (by omega)
  let N := H+1
  refine ⟨3*N,fun A => ⟨3^(A+3*N)*N,fun x h => ?_⟩⟩
  obtain ⟨b,big,lo,hi⟩ := truncate_input (Nat.succ_pos H) h
  obtain ⟨t,j,p⟩ := f (x/3^b) (le_trans (Nat.le_succ _) lo)
  have ht : t ≤ 3*N := by
    have mul := (Nat.le_div_iff_mul_le (by positivity)).mp p.ge
    have l := (Nat.le_mul_of_pos_right (2^t) (show 0 < 3^j by positivity)).trans
      ((Nat.le_mul_of_pos_left _ (show 0 < 3*z+1 by omega)).trans mul)
    exact Nat.lt_two_pow_self.le.trans (l.trans hi.le)
  have q : x/(2^t*3^(b+j))=3*z+1 := by
    rw [Nat.div_div_eq_div_mul] at p
    rw [pow_add,mul_left_comm]
    exact p
  exact ⟨t,ht,oddSteps t x+(b+j)+1,by omega,prefix_lift q (by omega)⟩


end
end Itinerary
end ConjectureLab.Collatz
