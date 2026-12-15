module

public import ConjectureLab.CollatzLinearSyncSet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The total square root of the residuals
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearSync

open Finset Partners Real Synchronization Tilt
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W D J M : ℕ}

variable {S : Finset Row} {P : Row} {ξ : ℝ}

def total (S : Finset Row) (ξ : ℝ) := ∑ P ∈ S, √(residual ξ P)

theorem total_pos (S : Finset Row) (ξ : ℝ) : 0 ≤ total S ξ :=
  sum_nonneg fun _ _ => sqrt_nonneg _

theorem after_le (S : Finset Row) (ξ : ℝ) (t z : ℕ) :
    total (act S t z) (centre ξ t z) ≤ ∑ P ∈ S, root ξ P t z :=
  sum_image_le_of_nonneg (f := fun P => √(residual (centre ξ t z) P))
    fun _ _ => sqrt_nonneg _

theorem total_mix (f : Valid S ξ) (R : Row) :
    mix bias R (total (act S 1 0) (centre ξ 1 0)) (total (act S 1 1) (centre ξ 1 1)) ≤
      total S ξ+S.card := by
  refine (mix_mono bias R (after_le _ _ _ _) (after_le _ _ _ _)).trans ?_
  rw [mix_sum]
  have q (P) (e : P ∈ S) :
      mix bias R (root ξ P 1 0) (root ξ P 1 1) ≤ √(residual ξ P)+1 := by
    exact (root_mix bias R (f P e)).trans (by linarith [sqrt_nonneg (residual ξ P)])
  apply (sum_le_sum q).trans
  simp only [sum_add_distrib,total,sum_const,nsmul_eq_mul,mul_one,le_refl]

theorem within (f : Valid S ξ) (h : total S ξ ≤ (n:ℝ)^2) (p : P ∈ S) :
    residual ξ P ≤ (n:ℝ)^4 := by
  have e : √(residual ξ P) ≤ (n:ℝ)^2 :=
    (single_le_sum (f := fun P => √(residual ξ P)) (fun _ _ => sqrt_nonneg _) p).trans h
  have q := pow_le_pow_left₀ (sqrt_nonneg _) e 2
  rwa [sq_sqrt (f _ p),← pow_mul] at q

theorem nearby (f : Valid S ξ) (h : total S ξ ≤ (n:ℝ)^2)
    {Q : Row} (p : P ∈ S) (q : Q ∈ S) (l : P.1 = Q.1) : P.2 ≤ Q.2+n^4 := by
  have a := within f h p
  have b := f Q q
  rw [Tilt.residual,l] at a
  rw [Tilt.residual] at b
  exact_mod_cast (show (P.2:ℝ) ≤ Q.2+(n:ℝ)^4 by linarith)

end
end ConjectureLab.Collatz.LinearSync
