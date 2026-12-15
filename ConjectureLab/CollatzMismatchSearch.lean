module

public import ConjectureLab.CollatzMismatchCompare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary search with a logarithmic budget and a pair of witnesses
-/

@[expose] public section
namespace ConjectureLab.Collatz.Mismatch

open Filter Finset LeadTrit Real Periods RecordSteps
open Palindrome (rank residue ones)

noncomputable section

variable {x y t d s i j k m n p q u v r w : ℕ}

/-- At j=p the test fails without inspecting the residue of slot zero. -/
def below (x p u q v j : ℕ) : Bool :=
  decide (j < p ∧ 2^(slot p q j)*x < 3^(Nat.log 3 x+(j*v-j*q/p*u)+1))

theorem below_iff (h : Neighbor p u q v) (a : 0 < x) (j : ℕ) :
    below x p u q v j = true ↔ j < p ∧ phaseOf x + residue (slot p q j) < log 3 := by
  rw [below,decide_eq_true_eq]
  exact and_congr_right fun b => by rw [← slot_rank h b,compare_phase a]

def bisect (f : ℕ → Bool) (l r : ℕ) : ℕ → ℕ
  | 0 => l
  | k+1 =>
    let m := (l+r)/2
    if f m then bisect f m r k else bisect f l m k

theorem bisect_spec (f : ℕ → Bool) (k l r : ℕ) (c : l < r) (b : r ≤ l+2^k)
    (g : f l = true) (d : f r = false) :
    let j := bisect f l r k
    l ≤ j ∧ j < r ∧ f j = true ∧ f (j+1) = false := by
  induction k generalizing l r with
  | zero =>
    simp only [pow_zero] at b
    exact ⟨le_rfl,c,g,show f (l+1) = false by rwa [show l+1=r by omega]⟩
  | succ k ih =>
    rw [bisect]
    rw [pow_succ] at b
    let m := (l+r)/2
    have e : l ≤ m := by unfold m; omega
    have t : m < r := by unfold m; omega
    by_cases w : f m = true
    · have z := ih m r t (by unfold m; omega) w d
      simp only [← show m = (l+r)/2 from rfl,ite_eq_left w]
      exact ⟨e.trans z.1,z.2⟩
    have u : l < m := e.lt_of_ne (by rintro h; exact w (h ▸ g))
    have z := ih l m u (by unfold m; omega) g (by simpa using w)
    simp only [← show m = (l+r)/2 from rfl,ite_eq_right w]
    exact ⟨z.1,z.2.1.trans t,z.2.2⟩

def cut (x p u q v : ℕ) : ℕ :=
  bisect (below x p u q v) 0 p (Nat.log2 p+1)

theorem cut_spec (h : Neighbor p u q v) (a : 0 < x) :
    let j := cut x p u q v
    j < p ∧ below x p u q v j = true ∧ below x p u q v (j+1) = false := by
  have l := h.pos.trans h.short
  have c : below x p u q v 0 = true := by
    rw [below_iff h a]
    simpa [slot,Palindrome.residue,LogTwoThree.diff,Palindrome.rank] using
      And.intro l (phase_bounds a).2
  have d : below x p u q v p = false := by simp [below]
  have f : p < 2^(Nat.log2 p+1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide) _
  exact (bisect_spec _ _ 0 p l (by rw [zero_add]; exact f.le) c d).2

end
end ConjectureLab.Collatz.Mismatch
