module

public import ConjectureLab.LogTwoThreeFactorials
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An upper bound for Chebyshev's ratio

Scale each new factorial factor to the same denominator 30. Only
eight unmatched factors remain on each side. They compare in order.
-/

@[expose] public section
namespace ConjectureLab
namespace LogTwoThree
open Finset

/-- The growth factor in the bound for the factorial ratio. -/
def growth : ℕ := 2^14 * 3^9 * 5^5

private def block (t d n : ℕ) := ∏ i ∈ range n, (30*t + d*(i+1))

private theorem block_step (t d n : ℕ) (hd : d*n = 30) :
    (n*(t+1)).factorial*d^n = (n*t).factorial * block t d n := by
  have aux (j : ℕ) : (n*t+j).factorial*d^j = (n*t).factorial * block t d j := by
    induction j with
    | zero => simp [block]
    | succ j ih =>
      have next : block t d (j+1) = block t d j * (30*t+d*(j+1)) := prod_range_succ _ _
      have eq : 30*t + d*(j+1) = d*(n*t+j+1) := by rw [← hd]; ring
      rw [← Nat.add_assoc, Nat.factorial_succ, pow_succ, next, ← mul_assoc _ (block t d j), ← ih, eq]
      ring
  rw [Nat.mul_add, Nat.mul_one, aux]

private theorem scaled_comparison (t : ℕ) :
    block t 1 30 * block t 30 1 ≤ block t 2 15 * block t 3 10 * block t 5 6 := by
  let z (i : ℕ) := 30*t+i
  have core : z 1*z 7*z 11*z 13*z 17*z 19*z 23*z 29 ≤
      z 6*z 10*z 12*z 15*z 18*z 20*z 24*z 30 := by
    repeat' apply Nat.mul_le_mul
    all_goals unfold z; omega
  let common := z 2*z 3*z 4*z 5*z 6*z 8*z 9*z 10*z 12*z 14*z 15*z 16*
    z 18*z 20*z 21*z 22*z 24*z 25*z 26*z 27*z 28*z 30*z 30
  have h := Nat.mul_le_mul_left common core
  unfold block
  norm_num only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.reduceAdd,
    Nat.reduceMul, one_mul, Nat.reduceSucc]
  unfold common z at h
  apply le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_)) <;> ac_rfl

theorem growth_bound (t : ℕ) : top t ≤ bottom t * growth^t := by
  induction t with
  | zero => simp [top,bottom]
  | succ t ih =>
    have num : top (t+1)*30 = top t * (block t 1 30 * block t 30 1) := by
      have a := block_step t 1 30 (by decide)
      have b := block_step t 30 1 (by decide)
      simp only [one_pow,mul_one,one_mul,pow_one] at a b
      unfold top
      rw [a,mul_assoc,b]
      ring
    have den : bottom (t+1) * (30*growth) =
        bottom t * (block t 2 15 * block t 3 10 * block t 5 6) := by
      unfold bottom
      rw [show 30*growth = 2^15 * 3^10 * 5^6 by decide]
      calc
        _ = ((15*(t+1)).factorial * 2^15) * ((10*(t+1)).factorial * 3^10) *
            ((6*(t+1)).factorial * 5^6) := by ac_rfl
        _ = _ := by
          rw [block_step _ _ _ (by decide), block_step _ _ _ (by decide),
            block_step _ _ _ (by decide)]
          ac_rfl
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 30)
    rw [num]
    apply (Nat.mul_le_mul ih (scaled_comparison t)).trans_eq
    rw [mul_right_comm, ← den, pow_succ]
    ac_rfl

theorem denominator_step {t D : ℕ} (h : Clears D (5*t)) (dp : 0 < D) :
    ∃ E : ℕ, 0 < E ∧ E ≤ D * growth^t ∧ Clears E (30*t) := by
  obtain ⟨E,ep,eq,clr⟩ := clear_factorials h dp
  refine ⟨E,ep,?_,clr⟩
  apply Nat.le_of_mul_le_mul_right _ (by unfold bottom; positivity : 0 < bottom t)
  rw [eq, mul_right_comm, mul_assoc]
  exact Nat.mul_le_mul_left _ (growth_bound t)


theorem thirty_denominator (t : ℕ) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2^(50*t) ∧ Clears D (30*t) := by
  obtain ⟨E,ep,eb,clr⟩ := denominator (5*t)
  obtain ⟨D,dp,db,hd⟩ := denominator_step clr ep
  refine ⟨D,dp,db.trans ?_,hd⟩
  have g : growth ≤ 2^40 := by decide
  apply (Nat.mul_le_mul eb (Nat.pow_le_pow_left g t)).trans_eq
  rw [show 4 = 2^2 by decide,← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  omega

/-- Two applications of the factorial bound, with one upward rounding
to a multiple of 30. The exponential factor per 30 integers is
323 times the growth factor, less than 2^48.21. -/
theorem sharp_denominator (t : ℕ) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 323^5 * (323*growth)^t ∧ Clears D (30*t) := by
  let r := (t+5)/6
  obtain ⟨E,ep,eb,clr⟩ := thirty_denominator r
  have covers : Clears E (5*t) := fun k kp hk => clr k kp (by unfold r; omega)
  obtain ⟨D,dp,db,hd⟩ := denominator_step covers ep
  refine ⟨D,dp,db.trans ?_,hd⟩
  have g : 2^50 ≤ 323^6 := by decide
  have left : E ≤ 323^(5+t) := by
    apply eb.trans
    rw [pow_mul]
    apply (Nat.pow_le_pow_left g r).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold r; omega)
  rw [mul_pow, ← mul_assoc, ← pow_add]
  exact Nat.mul_le_mul_right _ left

end LogTwoThree
end ConjectureLab
