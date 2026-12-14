module

public import ConjectureLab.CollatzCutPotential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The least net rise rate

The three counts on a path are the number of binary moves, the
number of rises and the number of ternary deletions. The difference
of the last two counts is the net number of factors of three.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Cuts
open Finset

noncomputable section

open Choices

variable {A : ℕ → Prop} {X Y : ℕ → ℕ} {p q t d b x y : ℕ}

inductive Passage (A : ℕ → Prop) (x : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop
  | start : A x → Passage A x 0 0 0 x
  | binary {t d b y z : ℕ} : Passage A x t d b y → Allowed y z → A z →
      Passage A x (t+1) (d+rise y z) b z
  | ternary {t d b y : ℕ} : Passage A x t d b y → A (y/3) →
      Passage A x t d (b+1) (y/3)

theorem along (alive : ∀ i, A (Y i)) (steps : ∀ i, Allowed (Y i) (Y (i+1))) (t : ℕ) :
    Passage A (Y 0) t (weight Y t) 0 (Y t) := by
  induction t with
  | zero => simpa [weight] using Passage.start (x := Y 0) (A := A) (alive 0)
  | succ i ih => rw [weight_next]; exact .binary ih (steps i) (alive _)

theorem Rim.estimate (c : Rim A X p) (h : Region A) (path : Passage A x t d b y) :
    potential X p y + t * weight X p + p*b ≤ potential X p x + p*d := by
  induction path with
  | start => simp
  | binary _ move yes ih =>
    have e := c.binary_step h move yes
    rw [Nat.succ_mul, Nat.mul_add]
    omega
  | ternary _ yes ih =>
    have e := c.ternary_step h yes
    rw [Nat.mul_succ]
    omega

/-- No path ending at or above its start beats the circuit, including
paths with any number of inserted ternary deletions. -/
theorem Rim.rate (c : Rim A X p) (h : Region A)
    (path : Passage A x t d b y) (le : x ≤ y) : t * weight X p + p*b ≤ p*d := by
  have e := c.estimate h path
  have m := potential_mono X p le
  omega

theorem Rim.attains (c : Rim A X p) : Passage A (X 0) p (weight X p) 0 (X 0) := by
  have path := along c.alive c.edge p
  rwa [c.loop] at path

theorem Rim.minimum (c : Rim A X p) (h : Region A)
    (cy : Circuit Y q) (alive : ∀ i, A (Y i)) : q * weight X p ≤ p * weight Y q := by
  have e := c.rate h (along alive cy.edge q) cy.loop.ge
  simpa using e

theorem Rim.unique_rate (c : Rim A X p) (h : Region A)
    (cy : Rim A Y q) : q * weight X p = p * weight Y q :=
  le_antisymm (c.minimum h cy.toCircuit cy.alive) (cy.minimum h c.toCircuit c.alive)

/-- The loss in the path inequality cannot decrease as a prefix
is extended. -/
theorem Rim.accumulate (c : Rim A X p) (h : Region A) (le : t ≤ q) :
    potential X p (X q) + q*weight X p + p*weight X t ≤
      potential X p (X t) + t*weight X p + p*weight X q := by
  induction q, le using Nat.le_induction with
  | base => exact le_rfl
  | succ i _ ih =>
    have step := c.binary_step h (c.edge i) (c.alive (i+1))
    rw [weight_next X i, Nat.succ_mul, Nat.mul_add]
    omega

/-- Every prefix of the reference lap realizes equality. -/
theorem Rim.exact (c : Rim A X p) (h : Region A) (le : t ≤ p) :
    potential X p (X t) + t*weight X p = potential X p (X 0) + p*weight X t := by
  have b := c.estimate h (along c.alive c.edge t)
  have e := c.accumulate h le
  rw [c.loop] at e
  rw [Nat.mul_zero] at b
  omega

end
end Cuts
end ConjectureLab.Collatz
