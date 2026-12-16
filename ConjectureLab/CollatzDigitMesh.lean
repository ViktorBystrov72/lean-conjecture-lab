module

public import ConjectureLab.LogTwoThreeCertificate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two unimodular translations with small logarithmic displacement

Add the two adjacent lattice vectors, retaining the old vector of the
opposite sign. The determinant controls the size of each new vector
using a lower bound on the error of the retained one.
-/

@[expose] public section
namespace ConjectureLab.Collatz.ClockLaw
open Real LogTwoThree
noncomputable section

variable {p d q e n H : ℕ}

structure Pair (p d q e : ℕ) : Prop where
  lp : 0 < p
  lq : 0 < q
  dp : d ≤ p
  eq : e ≤ q
  det : p*e = q*d+1
  left : 0 < diff p d
  right : diff q e < 0

/-- It suffices to control denominators strictly below twice the
reciprocal mesh size. -/
def Accuracy (n H : ℕ) : Prop :=
  0 < H ∧ ∀ p d : ℕ, 0 < p → p < 2*n → 2 ≤ H*|diff p d|

theorem Pair.products (h : Pair p d q e) :
    q*|diff p d| < 2 ∧ p*|diff q e| < 2 := by
  rw [abs_of_pos h.left,abs_of_neg h.right]
  have z : (p:ℝ)*e = (q:ℝ)*d+1 := by exact_mod_cast h.det
  have w : q*diff p d + p*(-diff q e) = log 3 := by
    unfold diff
    linear_combination log 3 * z
  have b := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
  have a := mul_pos (by exact_mod_cast h.lq : (0:ℝ) < q) h.left
  have c := mul_pos (by exact_mod_cast h.lp : (0:ℝ) < p) (neg_pos.mpr h.right)
  constructor <;> linarith only [a,b,c,w]

private theorem add_diff (p d q e : ℕ) :
    diff (p+q) (d+e) = diff p d + diff q e := by
  unfold diff
  push_cast
  ring

theorem Pair.move_left (h : Pair p d q e) (g : 0 < diff (p+q) (d+e)) :
    Pair (p+q) (d+e) q e :=
  ⟨by have := h.lp; omega,h.lq,Nat.add_le_add h.dp h.eq,h.eq,
    by nlinarith only [h.det],g,h.right⟩

theorem Pair.move_right (h : Pair p d q e) (g : diff (p+q) (d+e) < 0) :
    Pair p d (p+q) (d+e) :=
  ⟨h.lp,by have := h.lq; omega,h.dp,Nat.add_le_add h.dp h.eq,
    by nlinarith only [h.det],h.left,g⟩

private theorem denominator {r : ℝ} (p : 0 < n) (u : (q:ℝ)*r < 2)
    (l : 1 < n*r) : q < 2*n := by
  have w := mul_lt_mul_of_pos_left u (by exact_mod_cast p : (0:ℝ) < n)
  have a := mul_le_mul_of_nonneg_left l.le (Nat.cast_nonneg (α:=ℝ) q)
  exact_mod_cast (show (q:ℝ) < 2*n by linarith only [w,a])

private theorem cap {r : ℝ} (u : (p:ℝ)*|r| < 2) (v : 2 ≤ H*|r|) : p ≤ H := by
  exact_mod_cast (lt_of_mul_lt_mul_right (u.trans_le v) (abs_nonneg r)).le

theorem Pair.extend (a : 0 < n) (b : Accuracy n H) (h : Pair p d q e)
    (l : p ≤ H) (r : q ≤ H)
    (f : ¬(n*|diff p d| ≤ 1 ∧ n*|diff q e| ≤ 1)) :
    ∃ p' d' q' e', Pair p' d' q' e' ∧ p' ≤ H ∧ q' ≤ H ∧ p+q < p'+q' := by
  have nz : diff (p+q) (d+e) ≠ 0 := by
    intro y
    have w := improved (show 0 < p+q by have := h.lp; omega) (d+e)
    rw [y,abs_zero,mul_zero] at w
    exact not_le_of_gt zero_lt_one w
  rcases lt_or_gt_of_ne nz with g|g
  · have t := h.move_right g
    have w : 1 < n*|diff q e| := by
      rw [add_diff] at g
      apply lt_of_not_ge
      intro u
      apply f
      refine ⟨le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)) u,u⟩
      rw [abs_of_pos h.left,abs_of_neg h.right]
      linarith only [g]
    have k := denominator a h.products.2 w
    exact ⟨_,_,_,_,t,l,cap t.products.1 (b.2 p d h.lp k),by have := h.lp; omega⟩
  have t := h.move_left g
  have w : 1 < n*|diff p d| := by
    rw [add_diff] at g
    apply lt_of_not_ge
    intro u
    apply f
    refine ⟨u,le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)) u⟩
    rw [abs_of_pos h.left,abs_of_neg h.right]
    linarith only [g]
  have k := denominator a h.products.1 w
  exact ⟨_,_,_,_,t,cap t.products.2 (b.2 q e h.lq k),r,by have := h.lq; omega⟩

theorem small_basis (a : 0 < n) (b : Accuracy n H) :
    ∃ p d q e, Pair p d q e ∧ p ≤ H ∧ q ≤ H ∧
      n*|diff p d| ≤ 1 ∧ n*|diff q e| ≤ 1 := by
  have first : Pair 1 0 1 1 := by
    refine ⟨by decide,by decide,by decide,by decide,rfl,?_,?_⟩
    · simpa [diff] using log_pos (by norm_num : (1:ℝ) < 2)
    simpa [diff] using sub_neg.mpr (log_lt_log (by norm_num : (0:ℝ) < 2)
      (by norm_num : (2:ℝ) < 3))
  by_contra bad
  have loop (k : ℕ) : ∃ p d q e, Pair p d q e ∧ p ≤ H ∧ q ≤ H ∧ k ≤ p+q := by
    induction k with
    | zero => exact ⟨_,_,_,_,first,b.1,b.1,Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨p,d,q,e,h,l,r,f⟩ := ih
      have w := h.extend a b l r (fun z => bad ⟨_,_,_,_,h,l,r,z⟩)
      obtain ⟨_,_,_,_,t,u,v,g⟩ := w
      exact ⟨_,_,_,_,t,u,v,by omega⟩
  obtain ⟨_,_,_,_,_,l,r,f⟩ := loop (2*H+1)
  omega

end
end ConjectureLab.Collatz.ClockLaw
