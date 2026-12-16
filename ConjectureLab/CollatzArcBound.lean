module

public import ConjectureLab.CollatzOffsetBudget
public import ConjectureLab.CollatzCycleRowGap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Odd counts on both sides of a dyadic multiple

Near a nonzero multiple of 2^k the two signs are different.
To the right we can test the positive residual start. To the left a
nonzero negative start stays negative, giving a stronger estimate.
The proof of the latter uses a nonnegative binary decoder.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Arc

open Partners Delays OffsetGraph

variable {x n k t a d r w u : ℕ}

theorem right (h : 0 < r) (x k : ℕ) :
    2^k ≤ 4^oddSteps k (2^k*x+r)*r := by
  rw [oddSteps_affine]
  exact (Nat.le_mul_of_pos_right _ (shortcut_positive h k)).trans
    (CycleRows.slope_cap k r)

theorem positive_quotient (p : Read k r a w) (h : 0 < r) :
    2^k ≤ 3^a*r := by
  obtain ⟨g,j,e⟩ := p
  by_cases z : j=0
  · rw [z,mul_zero,add_zero] at e
    cases g with
    | nil => simp at e; omega
    | @snoc i _ b v _ _ =>
      have nz : ¬3 ∣ 2^i := fun l => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow l)
      rw [pow_succ',mul_assoc] at e
      omega
  rw [e]
  exact (Nat.le_mul_of_pos_right _ (by omega : 0 < j)).trans (Nat.le_add_left _ _)

theorem left (h : 0 < r) (e : n+r=2^k*x) :
    2^k ≤ 3^oddSteps k n*r := by
  have p := decode_read k r
  obtain ⟨v,g,_⟩ := realize_negative p.1 p.modEq (show 2^k ∣ n+r by rw [e]; exact dvd_mul_right _ _)
  rw [g.2]
  exact positive_quotient p h

theorem right_clock (p : 0 < x) (h : 0 < r) (c : Clock (2^k*x+r) t d) :
    2^k ≤ 4^d*r := by
  have g := OddBudget.length_lower c
    ((Nat.le_mul_of_pos_right _ p).trans (Nat.le_add_right (2^k*x) r))
  have l := (oddSteps_mono g _).trans_eq c.path.2
  exact (right h x k).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) l))

theorem left_clock (h : 0 < r) (e : n+r=2^k*x) (c : Clock n t d)
    (g : k ≤ t) : 2^k ≤ 3^d*r := by
  have l := (oddSteps_mono g _).trans_eq c.path.2
  exact (left h e).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) l))

def gap (n m : ℕ) : ℕ := n-m+(m-n)

/-- There is a factor of two for a possible earlier arrival on the
left. The start 2^(k-1) shows why it cannot be omitted at x = 1. -/
theorem off_center (p : 0 < x) (c : Clock n t d) (ne : n ≠ 2^k*x) :
    2^k ≤ 2*4^d*gap n (2^k*x) := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le lt.le
    have h : 0 < r := by omega
    rw [e,show gap n (n+r)=r by unfold gap; omega]
    rcases le_or_gt k t with g|g
    · exact (left_clock h e.symm c g).trans
        (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (by decide : 3 ≤ 4) d).trans
          (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))))
    have l := (Nat.le_mul_of_pos_right _ (show 0 < 3^d by positivity)).trans
      (ResidueBounds.integer_window c).1
    have b := Nat.pow_le_pow_right (by decide : 0 < 2) (show t+1 ≤ k from g)
    rw [pow_succ'] at b
    have := Nat.le_mul_of_pos_right (2^k) p
    apply le_trans (show 2^k ≤ 2*r by omega)
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le gt.le
  have h : 0 < r := by omega
  rw [show gap (2^k*x+r) (2^k*x)=r by unfold gap; omega]
  exact (right_clock p h c).trans
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))

theorem centered (p : 0 < x) :
    Clock (2^k*x) t d ↔ ∃ j, Clock x j d ∧ t=k+j := by
  rw [OddBudget.cut_iff (Nat.le_mul_of_pos_right (2^k) p),(halves k x).1,(halves k x).2]
  simp

end ConjectureLab.Collatz.Arc
