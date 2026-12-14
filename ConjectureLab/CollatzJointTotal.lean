module

public import ConjectureLab.CollatzJointDifference
public import ConjectureLab.CollatzJointMeans
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A universal bound for the total charge on distinct inputs
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Joint

noncomputable section

open Finset Filter Savings InverseMass Real ResidueBounds

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

def tax (x : ℕ) := if edge 18 ≤ x then due (fee (grade x)) x else 0

def cap (i : ℕ) :=
  (3666/10000)*amount (18+i) + (437/10000)*amount (17+i) +
  (249/10000)*amount (16+i) + (132/10000)*amount (15+i) +
  (208/10000)*amount (14+i)

theorem tax_nonneg (x : ℕ) : 0 ≤ tax x := by
  unfold tax due
  split
  · rename_i u
    have b : (1572864:ℝ) ≤ x := by exact_mod_cast (show 1572864 ≤ x from u)
    split
    · exact le_rfl
    exact div_nonneg (fee_nonneg _ _) (by linarith only [b])
  exact le_rfl

theorem cap_bound (i : ℕ) : cost 1 (18+i) ≤ cap i := by
  obtain ⟨a,b,c,d,e⟩ := row_constants
  have p (k : ℕ) (l : 15 ≤ k) : 32768 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) l
  have h := cost_step (k:=17+i) (by decide : 0 < 1) (p _ (by omega)) a
  have g := cost_step (k:=16+i) (by decide : 0 < 2) (p _ (by omega)) b
  have f := cost_step (k:=15+i) (by decide : 0 < 4) (p _ (by omega)) c
  have j := cost_step (k:=14+i) (by decide : 0 < 8) (p _ (by omega)) d
  have t := cost_bound (k:=14+i) (by decide : 0 < 16) (p _ (by omega)) e
  norm_num only [Nat.add_right_comm _ i 1,Nat.reduceAdd,Nat.reduceMul] at h g f j
  unfold cap
  linarith only [h,g,f,j,t]

theorem cap_sum (n : ℕ) : ∑ i ∈ range n, cap i ≤ 38853/100000 := by
  obtain ⟨a,b,c,d⟩ := mean_bounds
  simp only [cap,sum_add_distrib,← mul_sum]
  linarith only [(amount_tail 14 n).trans a,(amount_tail 15 n).trans b,
    (amount_tail 16 n).trans c,(amount_tail 17 n).trans mean_bound,(amount_tail 18 n).trans d]

theorem tax_interval (h : 18 ≤ k) :
    ∑ x ∈ Ico (edge k) (edge (k+1)), tax x = cost 1 k := by
  have e : band 1 k = Ico (edge k) (edge (k+1)) := by
    unfold band edge
    rw [pow_succ]
    congr 1
    ring
  rw [cost,e]
  apply sum_congr rfl
  intro x w
  obtain ⟨l,u⟩ := mem_Ico.mp w
  rw [tax,ite_eq_left ((edge_mono h).trans l),grade_eq l u]

theorem tax_bands (n : ℕ) :
    ∑ x ∈ range (edge (18+n)), tax x ≤ ∑ i ∈ range n, cap i := by
  induction n with
  | zero =>
    rw [sum_range_zero]
    exact le_of_eq (sum_eq_zero fun _ w => ite_eq_right (mem_range.mp w).not_ge)
  | succ n ih =>
    rw [← Nat.add_assoc,← sum_range_add_sum_Ico _ (edge_mono (Nat.le_succ (18+n))),
      sum_range_succ,tax_interval (show 18 ≤ 18+n by omega)]
    exact add_le_add ih (cap_bound n)

theorem tax_sum (S : Finset ℕ) : ∑ x ∈ S, tax x ≤ 38853/100000 := by
  let n := S.sup id
  have sub : S ⊆ range (edge (18+n)) := by
    intro x l
    have hx : x ≤ n := le_sup (f:=id) l
    have h := Nat.lt_two_pow_self (n:=18+n)
    rw [mem_range,edge]
    omega
  apply le_trans (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => tax_nonneg i))
  exact (tax_bands n).trans (cap_sum n)

end
end Joint
end ConjectureLab.Collatz
