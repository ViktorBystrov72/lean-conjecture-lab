module

public import ConjectureLab.CollatzResidueTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An integer test for the correction up to the first visit to one
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ResidueBounds

noncomputable section

open Finset Filter Partners Savings InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

/-- Compare the two sides as integers. An exhausted search only
succeeds if the shortcut orbit has reached one at that step. -/
def test : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,x,a,b => decide (x=1 ∧ a ≤ b)
  | t+1,x,a,b => if x=1 then decide (a ≤ b) else
      test t (shortcut x) (2*a) (if x%2=0 then b else 3*b)

theorem test_bound (u : test k x a b = true) (p : orbit shortcut t x = 1)
    (e : ∀ i < t, 1 < orbit shortcut i x) :
    2^t*a ≤ 3^(oddSteps t x)*b := by
  induction k generalizing x t a b with
  | zero =>
    have v := of_decide_eq_true u
    rcases t with _|i
    · simpa only [oddSteps,pow_zero,one_mul] using
        (show x=1 ∧ a≤b from v).2
    exact (False.elim ((show x=1 ∧ a≤b from v).1.not_gt (e 0 (by omega))))
  | succ k ih =>
    rcases t with _|i
    · change x=1 at p
      rw [test,ite_eq_left p] at u
      simp only [oddSteps,pow_zero,one_mul]
      exact of_decide_eq_true u
    have w : 1 < x := e 0 (by omega)
    rw [test,ite_eq_right w.ne'] at u
    have v := ih u (t:=i) p (fun j l => e (j+1) (by omega))
    rw [oddSteps,pow_add (3:ℕ),pow_succ (2:ℕ),mul_assoc,mul_assoc]
    split at v <;> rename_i g <;> simpa only [g,ite_true,ite_false,pow_zero,pow_one,
      one_mul] using v

theorem test_hits (u : test k x a b = true) :
    ∃ i ≤ k, orbit shortcut i x = 1 := by
  induction k generalizing x a b with
  | zero => exact ⟨0,le_rfl,(show x=1 ∧ a≤b from of_decide_eq_true u).1⟩
  | succ k ih =>
    rw [test] at u
    split at u
    · exact ⟨0,Nat.zero_le _,by assumption⟩
    obtain ⟨i,l,h⟩ := ih u
    exact ⟨i+1,by omega,h⟩

def testBlock : ℕ → ℕ → Bool
  | 0,x => decide (x=0) || test 174 x 200 (251*x)
  | k+1,x => testBlock k x && testBlock k (x+2^k)

theorem block_bound (u : testBlock k n = true) (p : 0 < x) (l : n ≤ x) (h : x < n+2^k) :
    test 174 x 200 (251*x) = true := by
  induction k generalizing n with
  | zero =>
    have z : n=x := by rw [pow_zero] at h; omega
    simpa [testBlock,z,p.ne'] using u
  | succ k ih =>
    rw [testBlock,Bool.and_eq_true] at u
    rw [pow_succ] at h
    rcases lt_or_ge x (n+2^k) with v|v
    · exact ih u.1 l v
    exact ih u.2 v (by omega)

theorem test_join (l : testBlock k n = true) (r : testBlock k (n+2^k) = true) :
    testBlock (k+1) n = true := by rw [testBlock,l,r]; rfl

end
end ResidueBounds
end ConjectureLab.Collatz
