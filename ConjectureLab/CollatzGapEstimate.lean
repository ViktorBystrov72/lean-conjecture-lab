module

public import ConjectureLab.CollatzGapBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing the block bounds without assumptions on the size of the starts
-/

@[expose] public section
namespace ConjectureLab.Collatz.SparseGap

open Sparse Filter Finset

noncomputable section

open Partners

variable {A d n x y t b : ℕ}

theorem estimate (g : NoGap A n) (p : 0 < A) (q : 0 < n) (e : d ≤ A*n)
    (a : distance d b x y ≤ 3^d) (l : b ≤ t) (u : oddSteps t x ≤ d)
    (v : oddSteps t y ≤ d) (h : ¬Meet t x y) :
    A*(t-b) < (mass t x y - mass b x y + A)*block A n := by
  let B := block A n
  have z : 0 < B := by unfold B block; positivity
  let j := (t-b)/B
  have f : b+B*j ≤ t := by
    have : B*j ≤ t-b := Nat.mul_div_le _ _
    omega
  have w := (many_blocks g e a u v h j f).trans (mono f x y)
  calc
    _ < A*(B*(j+1)) := Nat.mul_lt_mul_of_pos_left (Nat.lt_mul_div_succ _ z) p
    _ = (A*j+A)*B := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem round_up (p : 0 < A) (l : A ≤ d) :
    d ≤ A*(d/A+1) ∧ A*(d/A+1) ≤ 2*d := by
  refine ⟨(Nat.lt_mul_div_succ d p).le,?_⟩
  rw [Nat.mul_succ]
  have := Nat.mul_div_le d A
  omega

theorem coefficient (p : 0 < A) (l : A ≤ d) (g : NoGap A (d/A+1))
    (a : distance d b x y ≤ 3^d) (r : b ≤ t)
    (u : oddSteps t x ≤ d) (v : oddSteps t y ≤ d) (h : ¬Meet t x y) :
    A*(t-b) < 24*d^2 := by
  obtain ⟨lo,hi⟩ := round_up p l
  have e := estimate g p (Nat.succ_pos _) lo a r u v h
  apply e.trans_le
  have c : mass t x y - mass b x y + A ≤ 3*d := by unfold mass; omega
  have f : block A (d/A+1) ≤ 8*d := by
    rw [block,mul_assoc]
    omega
  exact (Nat.mul_le_mul c f).trans_eq (by ring)

/-- No explicit threshold is inferred from the rational subspace theorem. -/
theorem ready (R : RationalCase) (p : 0 < A) :
    ∀ᶠ d : ℕ in atTop, A ≤ d ∧ NoGap A (d/A+1) := by
  obtain ⟨N,f⟩ := eventually_atTop.1 (no_gap R p)
  filter_upwards [eventually_ge_atTop (N*A+A)] with d l
  exact ⟨by omega,f _ (le_trans ((Nat.le_div_iff_mul_le p).2 (by omega : N*A ≤ d))
    (Nat.le_succ _))⟩

end
end ConjectureLab.Collatz.SparseGap
