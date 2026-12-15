module

public import ConjectureLab.CollatzPalindromeCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-sided bounds at every position of the palindrome
-/

@[expose] public section
namespace ConjectureLab.Collatz.Palindrome

open Filter Finset LeadTrit Real LogTwoThree

noncomputable section

variable {x y t d s i j k m n q : ℕ}

open ResidueBounds

/-- Dividing this numerator by 2^i gives the value for zero error and initial phase log 3. -/
def center (i y : ℕ) := 3*place y*3^rank i

theorem center_pos (i y : ℕ) : 0 < center i y := by
  unfold center place
  positivity

theorem Minimal.offset (h : Minimal q x) (p : 0 < x) (a : i < q)
    (v : orbit shortcut i x = y) :
    log (↑(2^i*y : ℕ)) - log (↑(center i y)) = errorTerm i x + phaseOf x - log 3 := by
  have u := drift_eq p i
  rw [v,by_ones,← h.prefix a,diff] at u
  unfold phaseOf at u ⊢
  have r : 0 < y := v ▸ shortcut_positive p i
  unfold center place
  push_cast
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
  linarith only [u]

/-- No assumption that the input at i is minimal. Both inequalities apply during
a backwards traversal with any positive lower bound m on all inputs. -/
theorem Minimal.cone (h : Minimal q x) (p : 0 < x) (a : i < q)
    (v : orbit shortcut i x = y) (l : 0 < m) (f : ∀ j < q, m ≤ orbit shortcut j x) :
    3*m*(2^i*y) < 3*m*center i y+i*(2^i*y) ∧
    3*m*center i y < 3*m*(2^i*y)+(q-i)*center i y := by
  have u : 0 < y := v ▸ shortcut_positive p i
  have d := h.offset p a v
  have c := center_pos i y
  constructor
  · apply linear_log (by positivity) c
    have s := price (x:=x) (t:=i) l (fun j g => f j (by omega))
    apply lt_of_lt_of_le _ s
    apply mul_lt_mul_of_pos_left _ (by positivity)
    linarith only [d,(phase_bounds p).2]
  apply linear_log c (by positivity)
  have s := price (x:=y) (t:=q-i) l (fun j g => by
    rw [← v,← shortcut_orbit_add]
    exact f (i+j) (by omega))
  apply lt_of_lt_of_le _ s
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have w := error_step i (q-i) x
  rw [Nat.add_sub_of_le a.le,v] at w
  linarith only [w,d,h.drift,drift_eq p q,(residue_bounds h.record.1).1,
    (phase_bounds (shortcut_positive p q)).1]

end
end ConjectureLab.Collatz.Palindrome
