module

public import ConjectureLab.CollatzPeakExamples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A comparison problem with a different odd increment

This section concerns the rule with odd increment 5,077,565 only.
It illustrates the time restriction in the comparison of slopes.
None of the orbits below is asserted to be a Collatz cycle.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Peaks

noncomputable section

variable {a b c d e f i j k n p q s t u v w x y z : ℕ}

def inc : ℕ := 5077565
def base : ℕ := 200957807
def side : ℕ := 192637171

def modified (x : ℕ) : ℕ := if x%2 = 0 then x/2 else (3*x+inc)/2

def countOdd : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i+1, z => countOdd i (modified z) + z%2

theorem modified_add (i j x : ℕ) :
    orbit modified (i+j) x = orbit modified j (orbit modified i x) := by
  induction i generalizing x with
  | zero => simp [orbit]
  | succ i ih =>
    rw [Nat.succ_add]
    exact ih (modified x)

theorem count_add (i j x : ℕ) :
    countOdd (i+j) x = countOdd i x + countOdd j (orbit modified i x) := by
  induction i generalizing x with
  | zero => simp [countOdd,orbit]
  | succ i ih =>
    rw [Nat.succ_add,countOdd,ih,countOdd,orbit]
    omega

/-- Upper bound a/b on the slopes of all arrivals in at most k steps. -/
def checkBound : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, a, b => decide (b ≤ a)
  | k+1, y, a, b =>
      decide (b ≤ a) && checkBound k (2*y) (2*a) b &&
        (if inc ≤ 2*y ∧ (2*y-inc)%3 = 0 then
           checkBound k ((2*y-inc)/3) (2*a) (3*b)
         else true)

theorem check_correct (l : t ≤ k) (h : orbit modified t x = y)
    (test : checkBound k y a b = true) :
    3^countOdd t x*b ≤ 2^t*a := by
  induction k generalizing t y a b with
  | zero =>
    have e : t = 0 := by omega
    simpa [e,checkBound,countOdd] using test
  | succ k ih =>
    simp only [checkBound,Bool.and_eq_true,decide_eq_true_eq] at test
    cases t with
    | zero => simpa [countOdd] using test.1.1
    | succ t =>
      rw [modified_add t 1] at h
      let z := orbit modified t x
      change modified z = y at h
      have e : orbit modified t x = z := rfl
      rw [count_add t 1,e,countOdd,countOdd,pow_add,pow_succ]
      unfold modified at h
      split at h
      · rename_i r
        have q : z = 2*y := by omega
        have f := ih (by omega : t ≤ k) (e.trans q) test.1.2
        rw [r,Nat.zero_add,pow_zero]
        nlinarith only [f]
      rename_i r
      have m : z%2=1 := by omega
      have d : inc ≤ 2*y ∧ (2*y-inc)%3=0 := by unfold inc at *; omega
      have q : z = (2*y-inc)/3 := by unfold inc at *; omega
      have s := test.2
      rw [ite_eq_left d] at s
      have f := ih (by omega : t ≤ k) (e.trans q) s
      rw [m,Nat.zero_add,pow_one]
      nlinarith only [f]

end
end Peaks
end ConjectureLab.Collatz
