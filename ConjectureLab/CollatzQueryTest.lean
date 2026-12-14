module

public import ConjectureLab.CollatzQueryLate
import Mathlib.Tactic.Positivity

/-!
# A finite relative count test

A low fraction of marked pairs at several successive cutoffs forces
an empty starting set. The cutoffs are too large to make this an
efficient numerical test.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

open Finset Delays

variable {j J X B : ℕ}

def ratioTest (X B J : ℕ) : Bool :=
  decide (X < 2^J) && (List.range J).all fun j =>
    let Y := 304^(j+1)*X
    let D := B+13*(j+1)
    decide (608*(adjacent Y D).card ≤ (pending Y D).card)

theorem ratio_spec : ratioTest X B J ↔ X < 2^J ∧ ∀ j < J,
    608*(adjacent (304^(j+1)*X) (B+13*(j+1))).card ≤
      (pending (304^(j+1)*X) (B+13*(j+1))).card := by
  simp only [ratioTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]

theorem ratio_step (h : ratioTest X B J) (v : j ≤ J) :
    608^j*(pending X B).card ≤ (pending (304^j*X) (B+13*j)).card := by
  induction j with
  | zero => simp
  | succ j ih =>
    have t := (ih (by omega)).trans (late_lower _ _)
    rw [← mul_assoc,← pow_succ',show B+13*j+13=B+13*(j+1) by omega] at t
    rw [pow_succ',mul_assoc]
    exact (Nat.mul_le_mul_left 608 t).trans ((ratio_spec.mp h).2 j v)

theorem ratio_sound (h : ratioTest X B J) :
    ∀ x : ℕ, 0 < x → x ≤ X → ∃ D ≤ B, Arrival x D := by
  apply pending_empty.mp
  by_contra! a
  have p : 0 < (pending X B).card := Nat.pos_of_ne_zero a
  have l := (Nat.le_mul_of_pos_right _ p).trans ((ratio_step h le_rfl).trans (pending_le _ _))
  rw [show (608:ℕ)=304*2 from rfl,mul_pow] at l
  exact (ratio_spec.mp h).1.not_ge (Nat.le_of_mul_le_mul_left l (by positivity))

theorem ratio_iff : CollatzConjecture ↔ ∀ X, ∃ B J, ratioTest X B J := by
  constructor
  · intro h X
    obtain ⟨B,u⟩ := common_deadline h (304^X*X)
    refine ⟨B,X,ratio_spec.mpr ⟨Nat.lt_two_pow_self,fun j l => ?_⟩⟩
    have e : (pending (304^(j+1)*X) (B+13*(j+1))).card = 0 := by
      apply pending_empty.mpr
      intro x p a
      obtain ⟨D,b,t⟩ := u _ p (a.trans (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) l)))
      exact ⟨D,by omega,t⟩
    simp [adjacent,card_eq_zero.mp e]
  intro h x p
  obtain ⟨B,J,u⟩ := h x
  obtain ⟨D,_,g⟩ := ratio_sound u x p le_rfl
  exact ⟨D,g.1⟩

end ConjectureLab.Collatz.Census
