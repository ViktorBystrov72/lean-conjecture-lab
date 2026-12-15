module

public import ConjectureLab.CollatzHistorySummit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite certificate for paths with one or two halvings per odd input
-/

@[expose] public section
namespace ConjectureLab.Collatz.Histories

open Finset Filter Partners Frontier Savings Spectrum DyadicMin Increments InverseMass Periods Profiles
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

/-- Read an odd-to-odd path by appending the last gap. -/
inductive Short : ℕ → ℕ → ℕ → ℕ → Prop where
  | start (x : ℕ) (o : ¬2 ∣ x) : Short 0 0 x x
  | last {d t x y g z : ℕ} (r : Short d t x y) (k : g = 1 ∨ g = 2)
      (e : 3*y+1 = 2^g*z) (o : ¬2 ∣ z) : Short (d+1) (t+g) x z

theorem Short.spec (r : Short d t x z) : ¬2 ∣ x ∧ ¬2 ∣ z ∧ Path t d x z := by
  induction r with
  | start _ o => exact ⟨o,o,rfl,rfl⟩
  | last _ k e o ih => exact ⟨ih.1,o,ih.2.2.join (gap_path (by omega) e)⟩

/-- Test a candidate last gap of the competing path, then double its power
of two. Exhausting fuel without proving the cutoff always fails. -/
def gapsOK : ℕ → (ℕ → ℕ → ℕ → Bool) → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | fuel+1, next, d, p, q, b =>
    if p * 3^(d+1) ≤ 2^d * (b+2*p) then true
    else ((if (b+2*p)%3 = 0 then
        decide (3*p ≤ b+2*p) && next p q ((b+2*p)/3-p) else true) &&
      gapsOK fuel next d p (2*q) (2*b))

/-- p*v = q*y + D relates the two odd endpoints y and v. Equal endpoints
with identical scales are handled by induction on the length. -/
def certify : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | d+1, p, q, D =>
    let next := fun P Q E =>
      if P = Q ∧ E = 0 then true else certify d P Q E
    gapsOK 64 next d (2*p) (2*q) (2*(2*D+q)) &&
      gapsOK 64 next d (4*p) (2*q) (2*(4*D+q))

set_option maxHeartbeats 8000000 in
theorem certificate : certify 19 1 1 0 = true := by decide +kernel

end
end ConjectureLab.Collatz.Histories
