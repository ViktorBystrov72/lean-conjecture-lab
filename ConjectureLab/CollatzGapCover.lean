module

public import ConjectureLab.CollatzGapMove
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Checking a ternary partition of every desired difference from two onwards
-/

@[expose] public section
namespace ConjectureLab.Collatz.LongGap

open Partners Filter

noncomputable section

/-- At a leaf the data are length, predecessor distance and left input. -/
inductive Cover where
  | tip (s n r : ℕ)
  | fork (left middle right : Cover)

def check (m k : ℕ) : Cover → Bool
  | .tip s n r => valid m k s n r
  | .fork a b c => check m (k+1) a && check (m+3^k) (k+1) b &&
      check (m+2*3^k) (k+1) c

theorem sound {m k : ℕ} {tree : Cover} (v : check m k tree = true) :
    ∀ j, Reduces (m+3^k*j) := by
  induction tree generalizing m k with
  | tip s n r => exact progression v
  | fork a b c A B C =>
    simp only [check,Bool.and_eq_true] at v
    intro j
    have h := Nat.div_add_mod j 3
    rcases (by omega : j%3=0 ∨ j%3=1 ∨ j%3=2) with e|e|e
    · convert A v.1.1 (j/3) using 1
      rw [pow_succ,mul_assoc,show 3*(j/3)=j by omega]
    · convert B v.1.2 (j/3) using 1
      rw [pow_succ,mul_assoc,show 3*(j/3)=j-1 by omega]
      conv => lhs; rhs; rhs; rw [show j=j-1+1 by omega]
      ring
    convert C v.2 (j/3) using 1
    rw [pow_succ,mul_assoc  _ 3,show 3*(j/3)=j-2 by omega]
    conv => lhs; rhs; rhs; rw [show j=j-2+2 by omega]
    ring

end
end ConjectureLab.Collatz.LongGap
