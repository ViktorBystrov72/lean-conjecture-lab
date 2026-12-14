module

public import ConjectureLab.CollatzResidueShell
public import ConjectureLab.CollatzResidueTreeTable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Summing the charge over arbitrary finite sets of distinct large inputs
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ResidueBounds

noncomputable section

open Finset Filter Partners Savings InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

theorem chunk (p d : ℕ) :
    ∑ x ∈ Ico (d*p) ((d+1)*p), levy x = ∑ a ∈ range p, levy (d*p+a) := by
  rw [sum_Ico_eq_sum_range,Nat.succ_mul,Nat.add_sub_cancel_left]

theorem six_chunks (p : ℕ) :
    ∑ x ∈ Ico (6*p) (12*p), levy x =
      ∑ a ∈ range p, (levy (6*p+a) + levy (7*p+a) + levy (8*p+a) +
        (levy (9*p+a) + levy (10*p+a) + levy (11*p+a))) := by
  simp only [sum_add_distrib,← chunk]
  rw [sum_Ico_consecutive _ (by omega) (by omega),
    sum_Ico_consecutive _ (by omega) (by omega),
    sum_Ico_consecutive _ (by omega) (by omega),
    sum_Ico_consecutive _ (by omega) (by omega),
    sum_Ico_consecutive _ (by omega) (by omega)]

theorem sum_shell (h : 18 ≤ k) :
    ∑ x ∈ Ico (edge k) (edge (k+1)), levy x ≤ (521/1000)*amount (k-1) := by
  rw [edge_succ,edge,six_chunks,amount,show k-1+1=k by omega,sum_div,mul_sum]
  exact sum_le_sum fun _ w => six_levies h (mem_range.mp w)

theorem sum_shells (n : ℕ) :
    ∑ x ∈ range (edge (18+n)), levy x ≤
      (521/1000)*∑ i ∈ range n, amount (17+i) := by
  induction n with
  | zero =>
    rw [sum_range_zero,mul_zero]
    apply le_of_eq
    apply sum_eq_zero
    intro i w
    exact ite_eq_right (fun l => (mem_range.mp w).not_ge l.1)
  | succ n ih =>
    rw [← Nat.add_assoc,← sum_range_add_sum_Ico _ (edge_mono (Nat.le_succ (18+n))),
      sum_range_succ,mul_add]
    apply add_le_add ih
    have z := sum_shell (show 18 ≤ 18+n by omega)
    rwa [show 18+n-1=17+n by omega] at z

theorem levy_sum (S : Finset ℕ) : ∑ x ∈ S, levy x ≤ (521/1000)*(853/1000) := by
  let n := S.sup id
  have sub : S ⊆ range (edge (18+n)) := by
    intro x l
    have hx : x ≤ n := le_sup (f:=id) l
    have h := Nat.lt_two_pow_self (n:=18+n)
    rw [mem_range,edge]
    omega
  apply le_trans (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => levy_nonneg i))
  exact (sum_shells n).trans (mul_le_mul_of_nonneg_left
    ((amount_tail 17 n).trans mean_bound) (by norm_num))

end
end ResidueBounds
end ConjectureLab.Collatz
