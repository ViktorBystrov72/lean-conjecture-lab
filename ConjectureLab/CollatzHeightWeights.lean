module

public import ConjectureLab.CollatzHeightDeficit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A stronger linear weight for a folded level

The charge of a rank i is at least 2^a times its base weight at
level a. The first step in a costs less than 1.12 only at low
ranks. Subtract a linear allowance at ranks 0 through 115 to
obtain a uniform price of 1.12 per level.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

noncomputable section
open Finset Real

private def allowance (i : ℕ) : ℝ :=
  if i < 116 then 112/100 - (9999/10000)^2*(1+0.00104232*i) else 0

private theorem allowance_nonneg (i : ℕ) : 0 ≤ allowance i := by
  unfold allowance
  split
  · rename_i b
    have : (i:ℝ) ≤ 115 := by exact_mod_cast Nat.le_of_lt_succ b
    linarith
  exact le_rfl

private theorem allowance_total :
    ∑ i ∈ range 665, allowance i ≤ 665*(144/100-142948/100000) := by
  have cutoff : ∑ i ∈ range 665, allowance i = ∑ i ∈ range 116, allowance i := by
    symm
    apply sum_subset (range_mono (by decide : 116 ≤ 665))
    intro i _ l
    exact ite_eq_right (fun h => l (mem_range.mpr h))
  have formula (n : ℕ) (l : n ≤ 116) :
      ∑ i ∈ range n, allowance i =
        n*(112/100 - (9999/10000)^2) -
          (9999/10000)^2*0.00104232*n*((n:ℝ)-1)/2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih (by omega),allowance,ite_eq_left (by omega),Nat.cast_succ]
      ring
  rw [cutoff,formula 116 le_rfl]
  norm_num

private theorem double_level (a : ℕ) (l : 2 ≤ a) :
    1 + 3/2*(a:ℝ) ≤ 2^a := by
  induction a, l using Nat.le_induction with
  | base => norm_num
  | succ a h ih =>
    have t : (2:ℝ) ≤ a := by exact_mod_cast h
    rw [pow_succ,Nat.cast_succ]
    linarith only [ih,t]

private theorem price (i a : ℕ) :
    (9999/10000)^2*exp pitch^i - allowance i + 112/100*a ≤
      (9999/10000)^2*exp pitch^i*2^a := by
  have g := add_one_le_exp ((i:ℝ)*pitch)
  rw [exp_nat_mul] at g
  have p := mul_le_mul_of_nonneg_left pitch_bounds.1 (Nat.cast_nonneg (α:=ℝ) i)
  have l : 1 ≤ exp pitch^i := one_le_pow₀
    (one_le_exp_iff.mpr (by linarith only [pitch_bounds.1]))
  have b := allowance_nonneg i
  rcases a with _|_|a
  · simp [b]
  · norm_num
    unfold allowance
    split
    · linarith only [g,p]
    rename_i v
    have t : (116:ℝ) ≤ i := by exact_mod_cast le_of_not_gt v
    linarith only [g,p,t]
  have t := double_level (a+2) (by omega)
  have u := mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ exp pitch^i)
  have v := mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α:=ℝ) (a+2))
  push_cast at u v ⊢
  linarith only [u,v,b,Nat.cast_nonneg (α:=ℝ) a]

theorem calibrated_weight : TierWeight (142948/100000) 2 (112/100) := by
  obtain ⟨_,v,F,u,f⟩ := full_weight
  refine ⟨by norm_num,v,by norm_num,fun i => F i - allowance i,?_,?_⟩
  · rw [sum_sub_distrib]
    linarith only [u,allowance_total]
  intro i h
  obtain ⟨a,b⟩ := f i h
  refine ⟨(sub_le_self _ (allowance_nonneg i)).trans a,fun j => ?_⟩
  linarith only [b,price i j]

end
end ConjectureLab.Collatz.Returns
