module

public import ConjectureLab.CollatzPalindromeList
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer tests for a candidate predecessor in the prefix
-/

@[expose] public section
namespace ConjectureLab.Collatz.Palindrome

open Filter Finset LeadTrit Real LogTwoThree

noncomputable section

variable {x y t d s i j k m n q : ℕ}

/-- The number of leading ones in the first i positions of the prescribed word. -/
def target (q i : ℕ) := if i = q then rank i - 1 else rank i

def digit (q i : ℕ) := target q i + 1 - target q (i+1)

theorem Minimal.target_eq (h : Minimal q x) (a : i ≤ q) : target q i = ones i x := by
  rcases a.eq_or_lt with rfl|l
  · simp [target,h.total]
  rw [target,ite_eq_right l.ne,h.prefix l]

theorem Minimal.digit (h : Minimal q x) (a : i < q) :
    bit (orbit shortcut i x) = Palindrome.digit q i := by
  rw [Palindrome.digit,h.target_eq a.le,h.target_eq (show i+1 ≤ q from a)]
  have := ones_step i x
  omega

theorem Minimal.envelope (h : Minimal q x) (p : 0 < x) (a : i < q)
    (w : orbit shortcut i x = y) : 2^i*(y+1) < center i y + 3^i := by
  have d := count_identity p i
  rw [w] at d
  have e : Nat.log 3 y + rank i = Nat.log 3 x + oddSteps i x := by
    rw [h.prefix a]
    have := ones_sum i x
    omega
  have f := (shortcut_envelope i x).2
  rw [w] at f
  apply lt_of_le_of_lt f
  apply Nat.add_lt_add_right
  rw [center,place,mul_assoc,← pow_add,e,pow_add,mul_comm (3^Nat.log 3 x),mul_left_comm]
  exact Nat.mul_lt_mul_of_pos_left (place_bounds p).2 (by positivity)

def possible (q m i y : ℕ) : Bool :=
  decide (m ≤ y) && decide (bit y = digit q i) &&
  decide (2^i*(y+1) < center i y+3^i) &&
  decide (3*m*(2^i*y) < 3*m*center i y+i*(2^i*y))

theorem Minimal.possible (h : Minimal q x) (p : 0 < x) (b : Bottom q x k m) (a : i < q)
    (w : orbit shortcut i x = y) : Palindrome.possible q m i y = true := by
  subst y
  simp only [Palindrome.possible,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨b.least i a,h.digit a⟩,h.envelope p a rfl⟩,
    (h.cone p a rfl (b.pos p) b.least).1⟩

end
end ConjectureLab.Collatz.Palindrome
