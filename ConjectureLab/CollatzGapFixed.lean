module

public import ConjectureLab.CollatzGapOrdinary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A fixed positive state cannot repeat these sparse blocks forever
-/

@[expose] public section
namespace ConjectureLab.Collatz.LongGap

open Partners Filter

noncomputable section

open Delays Coalescence SparseGap

variable {L j x t a d k : ℕ}

/-- Each block begins with one odd input, followed by L-1 halvings. -/
inductive Blocks (L : ℕ) : ℕ → ℕ → Prop where
  | nil {x : ℕ} (p : 0 < x) : Blocks L 0 x
  | cons {x y j : ℕ} (e : 3*x+1 = 2^L*y) (r : Blocks L j y) : Blocks L (j+1) x

theorem Blocks.residue (p : Blocks L j x) (l : 3 ≤ L) :
    ∃ w, (2^L-3)*x = 1+2^(L*j)*w := by
  have b := Nat.pow_le_pow_right (by decide : 0 < 2) l
  induction p with
  | @nil x p =>
    have q := Nat.le_mul_of_pos_right (2^L-3) p
    refine ⟨(2^L-3)*x-1,?_⟩
    simp only [mul_zero,pow_zero,one_mul]
    omega
  | @cons x y j e _ ih =>
    obtain ⟨w,h⟩ := ih
    have f : 3*((2^L-3)*x) = 3+2^(L*(j+1))*w := by
      have q := congrArg ((2^L-3)*·) e
      rw [mul_add,mul_one,mul_left_comm _ (2^L),h,mul_add,mul_one,← mul_assoc (2^L),← pow_add,
        mul_left_comm _ 3] at q
      rw [Nat.mul_succ L,add_comm (L*j)]
      omega
    have c : Nat.Coprime 3 (2^(L*(j+1))) := (by decide : Nat.Coprime 3 2).pow_right _
    obtain ⟨z,rfl⟩ := c.dvd_of_dvd_mul_left (by omega : 3 ∣ 2^(L*(j+1))*w)
    rw [mul_left_comm _ 3] at f
    exact ⟨z,by omega⟩

theorem Blocks.height (p : Blocks L j x) (l : 3 ≤ L) (q : 0 < x) :
    2^(L*j) < (2^L-3)*x := by
  have b := Nat.pow_le_pow_right (by decide : 0 < 2) l
  have c := Nat.le_mul_of_pos_right (2^L-3) q
  obtain ⟨w,e⟩ := p.residue l
  have f : w ≠ 0 := by intro z; rw [z,mul_zero] at e; omega
  have := Nat.le_mul_of_pos_right (2^(L*j)) (Nat.pos_of_ne_zero f)
  omega

theorem no_infinite_blocks (l : 3 ≤ L) (q : 0 < x) : ¬∀ j, Blocks L j x := by
  intro p
  let m := (2^L-3)*x
  have u := (p m).height l q
  have y : m ≤ L*m := Nat.le_mul_of_pos_left _ (by omega)
  exact (Nat.lt_two_pow_self (n:=m)).not_ge
    ((Nat.pow_le_pow_right (by decide) y).trans u.le)

/-- An effective test with the unconditional quadratic deadline.
The unknown neighbour is not assumed to converge. -/
theorem predict (h : Clock x t a) (u : a ≤ d) (r : 2^k ≤ x) (v : threshold d ≤ k) :
    Arrival (x+1) (t+a) ↔ oddSteps k (x+1) ≤ d := by
  have f := clock_length h r
  rw [adjacent_clock h]
  refine ⟨fun q => (before_count q f).trans u,fun e => ?_⟩
  exact clock_meeting h f (r.trans (Nat.le_succ x))
    (at_threshold h.pos ((before_count h f).trans u) e v)

theorem predict_horizon (h : Clock x t a) (r : 2^(horizon a) ≤ x) :
    Arrival (x+1) (t+a) ↔ oddSteps (horizon a) (x+1) ≤ a :=
  predict h le_rfl r (unconditional_upper a)

end
end ConjectureLab.Collatz.LongGap
