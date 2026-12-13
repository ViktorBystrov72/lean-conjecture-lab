module

public import ConjectureLab.CollatzABCRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Count odd inputs by pairs of runs

Each piece has some odd inputs followed by halvings. Group the
pieces in pairs, allowing one final unpaired piece. The estimate
only uses the number of pieces and the sum of the odd counts.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ABC

noncomputable section

open Finset

variable {a b c x y z m n h k t u r s w v i j p q L D B H A Y R d g l e f : ℕ}

/-- k pieces starting at x, with u odd inputs in total. -/
inductive Hills : ℕ → ℕ → ℕ → Prop where
  | nil (x : ℕ) : Hills 0 x 0
  | step {x a b y k u : ℕ} (f : Runs x a b 0 y) (tail : Hills k y u) :
      Hills (k+1) x (a+u)

theorem Runs.pair (f : Runs x a b 0 y) (g : Runs y j c 0 z) : Runs x a b j y :=
  ⟨f.pos,f.first,f.peak,g.first⟩

theorem Hills.bound (f : Hills k x u) (S : RadicalBound 900 L)
    (r : Rate n q) (ok : Ready L h) (hi : x+1 ≤ 2^h) :
    (200*h+117*u)^q ≤ 2^(n*(k+1))*(200*h)^q := by
  induction k using Nat.twoStepInduction generalizing x u h with
  | zero =>
    cases f
    rw [mul_zero,add_zero]
    exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  | one =>
    cases f with
    | step a t =>
      cases t
      exact r.pay_last ok (a.budget S ok hi)
  | more k ih _ =>
    cases f with
    | step a t =>
      cases t with
      | step b t =>
        have pair := a.pair b
        have grow := pair.grow b S ok hi
        have next := ih t (ok.mono (by omega)) grow
        rw [← add_assoc]
        exact r.pay_pair ok (pair.budget S ok hi) next

end
end ABC
end ConjectureLab.Collatz
