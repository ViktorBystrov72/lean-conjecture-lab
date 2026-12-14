module

public import ConjectureLab.CollatzABCDenominators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Powers of two variable words in a single parity segment

There is no prescribed upper bound on the two word lengths or
on the gap between the two powers. The first copy at each end
must move its own starting point. The gap is unconstrained.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ABC

noncomputable section

open Finset

variable {a b c x y z m n h k t u r s w v i j p q L D B H A Y R d g l e f : ℕ}

variable {α β : ℤ}
open Sparse

/-- True shortcut inputs of the form U^n, arbitrary g inputs, V^k.
The first copy of each repeated word changes the state. -/
structure Pair (x p n g q k : ℕ) : Prop where
  start : 0 < x
  first : 0 < p
  left : 0 < n
  second : 0 < q
  right : 0 < k
  initial : Power x p n
  final : Power (orbit shortcut (p*n+g) x) q k
  move : orbit shortcut p x ≠ x
  move' : orbit shortcut q (orbit shortcut (p*n+g) x) ≠ orbit shortcut (p*n+g) x

def size (x p g q : ℕ) : ℕ := 3^(2*(p+q)+g)*(x+1)

theorem size_eq (x p g q : ℕ) : size x p g q = budget x (3^(p+q)) g := by
  rw [size,budget,pow_add,mul_comm 2,pow_mul]

theorem Pair.estimate (e : Pair x p n g q k) (S : RadicalBound m L) :
    (2^(p*n+(g+q*k)))^m ≤ (18*size x p g q)^m * max (4*(size x p g q)^2) (L^m) := by
  let y := orbit shortcut (p*n) x
  let z := orbit shortcut (p*n+g) x
  obtain ⟨α,a⟩ := pair_link e.initial z e.start e.first e.second e.move
  obtain ⟨β,b⟩ := pair_link e.final x (shortcut_positive e.start _) e.second e.first e.move'
  change Link (3^(q+p)) (denom z q*denom x p*z) _ _ _ _ at b
  rw [add_comm q p,mul_comm (denom z q) (denom x p)] at b
  have le : denom x p * denom z q ≤ 3^(p+q) := by
    rw [pow_add]
    exact Nat.mul_le_mul (denom_le _ _) (denom_le _ _)
  have mid : 2^g*z = 3^oddSteps g y*y + intercept y g := by
    unfold z
    rw [shortcut_orbit_add]
    exact evaluate y g
  rw [size_eq]
  exact S.window le (by positivity) a mid b (oddSteps_le _ _) (intercept_le _ _)

theorem Pair.explicit (e : Pair x p n g q k) (S : LogInput) (pd : 0 < d)
    (big : threshold (3*d) (cutoff (3*d)) 18 4 ≤ size x p g q) :
    (2^(p*n+(g+q*k)))^d ≤ (size x p g q)^(d+1) :=
  absorb (e.estimate (S.bound (by omega : 3 ≤ 3*d))) (by unfold size; positivity) big

end
end ABC
end ConjectureLab.Collatz
