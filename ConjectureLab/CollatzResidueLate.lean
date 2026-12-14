module

public import ConjectureLab.CollatzResidueBands
public import ConjectureLab.CollatzResidueTransport
public import ConjectureLab.CollatzResidueShadowTable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The end of the path and the possible initial multiple of three
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ResidueBounds

noncomputable section

open Finset Filter Partners Savings InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

/-- The last 255 inputs cost at most one unit each, and
the bound for an earlier, insufficiently long prefix is geometric. -/
def late (k : ℕ) : ℝ := 1 / (16382*2^(k-255))

def exception (x : ℕ) : ℝ := if 3 ∣ x ∧ x%2≠0 then 1/16382 else 0

theorem late_nonneg (k : ℕ) : 0 ≤ late k := by unfold late; positivity

theorem exception_nonneg (x : ℕ) : 0 ≤ exception x := by
  rw [exception]
  split <;> norm_num

theorem late_total (t : ℕ) : ∑ i ∈ range t, late (t-(i+1)) ≤ 257/16382 := by
  simp only [Nat.add_comm _ 1,← Nat.sub_sub,sum_range_reflect]
  have b : ∑ i ∈ range t, late i ≤ ∑ i ∈ range (255+t), late i :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => late_nonneg i)
  apply b.trans
  rw [sum_range_add]
  have f : ∑ i ∈ range 255, late i = 255/16382 := by
    rw [sum_congr rfl (g:=fun _ => (1:ℝ)/16382) (by
      intro i hi
      rw [late,Nat.sub_eq_zero_of_le (mem_range.mp hi).le,pow_zero,mul_one])]
    rw [sum_const,card_range,nsmul_eq_mul]
    norm_num
  have e (i : ℕ) : late (255+i) = (1/2)^i / 16382 := by
    rw [late,Nat.add_sub_cancel_left,one_div_pow,div_div,
      mul_comm (16382:ℝ)]
  simp only [f,e,← sum_div]
  rw [geom_sum_eq (by norm_num : (1:ℝ)/2 ≠ 1),
    show (1:ℝ)/2-1= -(1/2) by norm_num,div_neg_eq_neg_div,div_div_eq_mul_div]
  linarith only [show (0:ℝ) ≤ (1/2)^t by positivity]

theorem exception_total (x t : ℕ) :
    ∑ i ∈ range t, exception (orbit shortcut i x) ≤ 1/16382 := by
  let U := fun i => 3 ∣ orbit shortcut i x ∧ orbit shortcut i x%2≠0
  have mono : ∀ i j : ℕ, U i → i < j → ¬U j := by
    intro i j f l g
    have e : 0 < oddSteps (i+1) x := by
      rw [oddSteps_add i 1 x]
      simp [oddSteps,f.2]
    exact unit_target (e.trans_le (oddSteps_mono l x)) g.1
  by_cases h : ∃ i ∈ range t, U i
  · obtain ⟨i,hi,u⟩ := h
    rw [sum_eq_single i]
    · exact le_of_eq (ite_eq_left u)
    · intro j _ ne
      apply ite_eq_right
      rcases lt_or_gt_of_ne ne with w|w
      · exact fun e => mono j i e w u
      exact mono i j u w
    exact fun a => (a hi).elim
  push Not at h
  rw [sum_eq_zero (f:=fun i => exception (orbit shortcut i x))
    (fun i l => ite_eq_right (h i l))]
  norm_num

theorem debit_le (p : 16384 ≤ x) (k : ℕ) :
    debit k x ≤ 1 / ((x:ℝ)-2) := by
  have b : (16384:ℝ) ≤ x := by exact_mod_cast p
  exact div_le_div_of_nonneg_right (fee_le _ _) (by linarith only [b])

theorem debit_unit (p : 16384 ≤ x) (k : ℕ) : debit k x ≤ 1/16382 := by
  have b : (16384:ℝ) ≤ x := by exact_mod_cast p
  exact (debit_le p k).trans (one_div_le_one_div_of_le (by norm_num) (by linarith only [b]))

theorem far_late (p : 16384 ≤ x) (l : 255 ≤ k) (h : k < grade x - 1) :
    debit k x ≤ late k := by
  have r : 16384*2^(k-255) ≤ x := calc
    _ ≤ 2^255*2^(k-255) := Nat.mul_le_mul_right _ (by decide +kernel)
    _ = 2^k := by rw [← pow_add,Nat.add_sub_of_le l]
    _ ≤ 2^(grade x) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ x := by
      have b := (grade_bound (x:=x) (by omega)).1
      rw [edge] at b
      omega
  have b : 16384*(2:ℝ)^(k-255) ≤ x := by exact_mod_cast r
  apply (debit_le p k).trans
  apply one_div_le_one_div_of_le (by positivity)
  linarith only [b,one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=k-255)]

theorem debit_estimate (p : 16384 ≤ x) (k : ℕ) :
    debit k x ≤ levy x + late k + exception x := by
  have a := levy_nonneg x
  have b := late_nonneg k
  have c := exception_nonneg x
  rcases lt_or_ge k 255 with l|l
  · have z : late k = 1/16382 := by
      rw [late,Nat.sub_eq_zero_of_le l.le,pow_zero,mul_one]
    linarith only [debit_unit p k,z,a,c]
  by_cases g : x < edge 18
  · have u : debit k x = 0 := by
      rw [debit,fee_vanish (g.trans_le (by decide : edge 18 ≤ 2097152)) l,zero_div]
    linarith only [u,a,b,c]
  by_cases f : 3 ∣ x
  · by_cases e : x%2=0
    · have u : debit k x = 0 := by simp [debit,fee,lost,e]
      linarith only [u,a,b,c]
    rw [exception,ite_eq_left ⟨f,e⟩]
    linarith only [debit_unit p k,a,b]
  rcases lt_or_ge k (grade x-1) with j|j
  · linarith only [far_late p l j,a,c]
  have m : debit k x ≤ levy x := by
    rw [levy,ite_eq_left ⟨not_lt.mp g,f⟩]
    have q : (16384:ℝ) ≤ x := by exact_mod_cast p
    exact div_le_div_of_nonneg_right (fee_anti x j) (by linarith only [q])
  linarith only [m,b,c]

end
end ResidueBounds
end ConjectureLab.Collatz
