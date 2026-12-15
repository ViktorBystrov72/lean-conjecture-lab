module

public import ConjectureLab.CollatzLinearSyncRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reducing all residuals by one common extension
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearSync

open Finset Partners Real Synchronization Tilt
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W D J M : ℕ}

variable {S : Finset Row} {P : Row} {ξ : ℝ}

theorem hundred (n : ℕ) : (99/100:ℝ)^(100*n)*2^n ≤ 1 := by
  rw [pow_mul,← mul_pow]
  exact pow_le_one₀ (by positivity) (by norm_num)

theorem damp (R : Row) (p : 0 ≤ residual ξ P) (b : residual ξ P ≤ 2^n) :
    digits bias (100*n) R (root ξ P (100*n)) ≤ 101 := by
  have u : √(residual ξ P) ≤ 2^n := by
    apply (sqrt_le_left (by positivity)).mpr
    exact b.trans (by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega))
  have a := mul_le_mul_of_nonneg_left u (by positivity : (0:ℝ) ≤ (99/100)^(100*n))
  linarith only [a,root_decay bias R p (100*n),hundred n,
    show (0:ℝ) ≤ (99/100)^(100*n) by positivity]

theorem smooth (s : S.Nonempty) (f : Valid S ξ)
    (b : ∀ P ∈ S, residual ξ P ≤ 2^n) :
    ∃ z < 2^(100*n), total (act S (100*n) z) (centre ξ (100*n) z) ≤ 102*S.card := by
  obtain ⟨R,p⟩ := s
  have h : digits bias (100*n) R (fun z => ∑ P ∈ S, root ξ P (100*n) z) <
      102*(S.card:ℝ) := by
    rw [Mass.sum _ _ (fun P => root ξ P (100*n))]
    refine (sum_le_sum fun P e => damp R (f P e) (b P e)).trans_lt ?_
    rw [sum_const,nsmul_eq_mul]
    have l : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨R,p⟩)
    linarith
  obtain ⟨z,a,g⟩ := choose_digits bias R (100*n) h
  exact ⟨z,a,(after_le S ξ _ _).trans g.le⟩

theorem rest_growth (p : 0 ≤ residual ξ P) (t z : ℕ) :
    residual (centre ξ t z) (branch t z P)+1 ≤ 2^t*(residual ξ P+1) := by
  induction t generalizing P ξ z with
  | zero =>
    simp only [Tilt.residual,centre,branch,label,orbit,oddSteps,pow_zero,one_mul,
      add_zero,div_one]
    push_cast
    linarith
  | succ t ih =>
    have h (i : ℕ) : residual (centre ξ 1 i) (branch 1 i P)+1 ≤ 2*(residual ξ P+1) := by
      have u := rest_step P ξ i
      have := parity_le P i
      rcases (by omega : parity P i=0 ∨ parity P i=1) with e|e <;>
        rw [e] at u <;> norm_num at u <;> linarith only [p,u]
    have e : z = 2^1*(z/2)+z%2 := (Nat.div_add_mod z 2).symm
    rw [e,show t+1=1+t by omega,branch_add,centre_add,pow_add,pow_one]
    refine (ih (rest_nonneg p 1 _) _).trans ?_
    rw [mul_comm (2:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (h _) (by positivity)

end
end ConjectureLab.Collatz.LinearSync
