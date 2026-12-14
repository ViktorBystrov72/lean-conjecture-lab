module

public import ConjectureLab.CollatzQueryShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Replacing a weighted step by a Pascal step

Through order m the replacement is exact on the truncated correction.
At order m+1 there is one row left over. No higher rows occur.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

noncomputable section

def series (m : ℕ) : Rows := fun d y => if d ≤ m then coeff d y else 0

def corrected (m j n : ℕ) := run j n (series m)

theorem series_zero : series 0 = atom 0 baseRow := by
  funext d y
  cases d <;> simp [series,atom,coeff]

theorem series_succ (m : ℕ) :
    series (m+1) = series m + atom (m+1) (coeff (m+1)) := by
  funext d y
  by_cases e : d=m+1
  · simp [series,atom,e]
  simp [series,atom,e,show d ≤ m+1 ↔ d ≤ m by omega]

theorem correction_residual (m : ℕ) :
    transfer (series m) - pascal (series m) = atom (m+1) (defect (coeff m)) := by
  funext d y
  cases d with
  | zero => simp [transfer,pascal,series,atom,coeff,base_double]
  | succ d =>
    rcases lt_trichotomy d m with l|rfl|l
    · have e : series m d = coeff d := by funext z; simp [series,l.le]
      have a : series m (d+1) = coeff (d+1) := by
        funext z; simp [series,show d+1 ≤ m by omega]
      simp only [Pi.sub_apply,transfer,pascal,e,a,coeff_step,sub_self,atom]
      rw [ite_eq_right (by omega)]
    · have e : series d d = coeff d := by funext z; simp [series]
      simp only [Pi.sub_apply,transfer,pascal,e]
      simp [series,atom,defect]
    have e : series m d = fun _ => 0 := by funext z; simp [series,not_le.mpr l]
    simp only [Pi.sub_apply,transfer,pascal,e]
    simp [series,atom,oddRow,show ¬d+1≤m by omega,l.ne']

theorem corrected_zero (j n : ℕ) : corrected 0 j n = mixed j n := by
  rw [corrected,series_zero,mixed]

theorem corrected_succ (m j n d y : ℕ) :
    corrected (m+1) j n d y - corrected m j n d y =
      run j n (atom (m+1) (coeff (m+1))) d y := by
  rw [corrected,corrected,series_succ,run_add]
  exact add_sub_cancel_left _ _

theorem replacement (m j n d y : ℕ) :
    corrected m (j+1) n d y - corrected m j (n+1) d y =
      run j n (atom (m+1) (defect (coeff m))) d y := by
  rw [← correction_residual,run_sub,run_transfer,run_pascal]
  rfl

theorem term_estimate (i j n d y : ℕ) :
    |run j n (atom i (coeff i)) (d+i) y| ≤ budget i * mixed j n d y :=
  run_atom_le (coeff_row i).zero (coeff_le i) j n i d y

theorem residual_estimate (m j n d y : ℕ) :
    |run j n (atom (m+1) (defect (coeff m))) (d+(m+1)) y| ≤
      4*budget m * mixed j n d y :=
  run_atom_le (coeff_row m).error.zero (defect_le (coeff_le m)) j n (m+1) d y

end
end ConjectureLab.Collatz.Census
