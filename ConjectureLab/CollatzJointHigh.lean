module

public import ConjectureLab.CollatzJointTotal
public import ConjectureLab.CollatzResidueOutcome
public import ConjectureLab.CollatzPhase
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Logarithmic error below log (3/2) on every high simple path
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Joint

noncomputable section

open Finset Filter Savings InverseMass Real ResidueBounds

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

open Peaks

theorem far (p : 16384 ≤ x) (l : 255 ≤ k) (h : k < grade x) :
    debit k x ≤ late k := by
  have r : 16384*2^(k-255) ≤ x := calc
    _ ≤ 2^255*2^(k-255) := Nat.mul_le_mul_right _ (by decide +kernel)
    _ = 2^k := by rw [← pow_add,Nat.add_sub_of_le l]
    _ ≤ 2^(grade x) := Nat.pow_le_pow_right (by decide) h.le
    _ ≤ x := by
      have b := (grade_bound (x:=x) (by omega)).1
      rw [edge] at b
      omega
  have b : 16384*(2:ℝ)^(k-255) ≤ x := by exact_mod_cast r
  apply (debit_le p k).trans
  apply one_div_le_one_div_of_le (by positivity)
  linarith only [b,one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=k-255)]

theorem debit_tax (x : ℕ) (l : 255 ≤ k) (h : grade x ≤ k) (u : ¬3 ∣ x) :
    debit k x ≤ tax x := by
  by_cases g : x < edge 18
  · rw [debit,fee_vanish (g.trans_le (by decide : edge 18 ≤ 2097152)) l,zero_div]
    exact tax_nonneg _
  have p : (1572864:ℝ) ≤ x := by exact_mod_cast (show 1572864 ≤ x from not_lt.mp g)
  rw [tax,ite_eq_left (not_lt.mp g),due,ite_eq_right u]
  exact div_le_div_of_nonneg_right (fee_anti x h) (by linarith only [p])

theorem debit_bound (p : 16384 ≤ x) (k : ℕ) :
    debit k x ≤ tax x + late k + exception x := by
  have a := tax_nonneg x
  have b := late_nonneg k
  have c := exception_nonneg x
  rcases lt_or_ge k 255 with l|l
  · have z : late k = 1/16382 := by
      rw [late,Nat.sub_eq_zero_of_le l.le,pow_zero,mul_one]
    linarith only [debit_unit p k,z,a,c]
  by_cases f : 3 ∣ x
  · by_cases e : x%2=0
    · have u : debit k x = 0 := by simp [debit,fee,lost,e]
      linarith only [u,a,b,c]
    rw [exception,ite_eq_left ⟨f,e⟩]
    linarith only [debit_unit p k,a,b]
  rcases lt_or_ge k (grade x) with j|j
  · linarith only [far p l j,a,c]
  linarith only [debit_tax x l j f,b,c]

theorem path_tax (h : ∀ i < t, 16384 ≤ orbit shortcut i x)
    (s : Set.InjOn (fun i => orbit shortcut i x) ↑(range t)) :
    bill t x ≤ ∑ z ∈ Periods.vertices x t, tax z + 257/16382 + 1/16382 := by
  rw [Periods.vertices,sum_image s]
  unfold bill
  apply (sum_le_sum (s:=range t) (fun i hi =>
    debit_bound (h i (mem_range.mp hi)) (t-(i+1)))).trans
  rw [sum_add_distrib,sum_add_distrib]
  exact add_le_add (add_le_add le_rfl (late_total t)) (exception_total x t)

theorem path_error (h : ∀ i < t, 16384 ≤ orbit shortcut i x)
    (s : Set.InjOn (fun i => orbit shortcut i x) ↑(range t)) :
    errorTerm t x ≤ ∑ z ∈ Periods.vertices x t, tax z + 258/16382 + 2/8190 := by
  rcases t with _|t
  · norm_num [errorTerm,orbit,Periods.vertices]
  have r : 8192 ≤ orbit shortcut (t+1) x := by
    have g := h t (by omega)
    rw [shortcut_orbit_add]
    change 8192 ≤ shortcut (orbit shortcut t x)
    rw [shortcut]
    split <;> omega
  have bound (i : ℕ) (l : i ≤ t+1) : 2 < orbit shortcut i x := by
    rcases l.eq_or_lt with e|e
    · subst i
      omega
    exact lt_of_lt_of_le (by decide : 2 < 16384) (h i e)
  obtain ⟨p,u⟩ := transport bound
  have z : shifted (t+1) x ≤ x := sub_le_self _
    ((by norm_num : (0:ℝ) ≤ 2).trans (offset_floor _ _))
  unfold errorTerm
  linarith only [u,log_le_log p z,path_tax h s,terminal r]

theorem log_margin : 38853/100000 + 258/16382 + 2/8190 < log 3 - log 2 := by
  linarith only [log_three_gt_d9,log_two_lt_d9]

theorem high_error (h : ∀ i < t, 16384 ≤ orbit shortcut i x)
    (s : Set.InjOn (fun i => orbit shortcut i x) ↑(range t)) :
    errorTerm t x < log 3 - log 2 :=
  (path_error h s).trans_lt ((add_le_add_left
    (add_le_add_left (tax_sum _) _) _).trans_lt log_margin)

end
end Joint
end ConjectureLab.Collatz
