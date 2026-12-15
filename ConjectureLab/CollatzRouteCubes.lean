module

public import ConjectureLab.CollatzRouteLifts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The sum of cubes for a single sequence of bounded widths
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Real

open Mixing
open scoped ComplexConjugate

theorem path_square (n x : ℕ) (w : List Bool) :
    fourier.path n x w = product n x w ^ 2 := by
  induction w generalizing n x with
  | nil => simp [Kernel.path,product]
  | cons c w ih =>
    rw [Kernel.path,product,ih,mul_pow]
    rfl

theorem cube_le {a : Rates} (p : Penalty a) (l : w.length ≤ n) (ne : w ≠ []) (x : ℕ) :
    product n x w ^ 3 ≤ 2*fourier.attenuated a n x w := by
  have r := (p.square l ne x).trans (mul_le_of_le_one_left
    (sq_nonneg _) (amp_high _ _))
  have u := le_of_sq_le_sq r (pow_nonneg a.pos.le _)
  have v : product n x w ≤ 2*a.r^hits n x w := by
    linarith only [mul_le_mul_of_nonneg_right a.half (product_low n x w),u]
  rw [Kernel.attenuated,path_square,pow_succ,mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left v (sq_nonneg _)

def cube (b n x : ℕ) (w : List Bool) : ℝ :=
  if 27^b ∣ x then 0 else product n x w^3

theorem cube_nonneg (b n x : ℕ) (w : List Bool) : 0 ≤ cube b n x w := by
  unfold cube
  split
  · exact le_rfl
  exact pow_nonneg (product_low _ _ _) _

theorem small_cubes {ε : ℝ} (e : 0 < ε) :
    ∃ C J : ℕ, ∀ b : ℕ, 128 ≤ b → ∃ w : List Bool,
      b ≤ w.length ∧ w.length ≤ C*b*(readout b)^J ∧
      (∑ x ∈ range (27^(b+w.length)), cube b (b+w.length) x w) < ε := by
  obtain ⟨a,p⟩ := penalty
  obtain ⟨C,J,s⟩ := fourier.selection a (show 0 < ε/2 by positivity)
  refine ⟨C,J,?_⟩
  intro b h
  obtain ⟨w,l,u,r⟩ := s b h
  refine ⟨w,l,u,?_⟩
  have ne : w ≠ [] := by rintro rfl; simp at l; omega
  let n := b+w.length
  calc
    _ = ∑ x ∈ active b n, product n x w ^ 3 := by
      rw [active,sum_filter]
      simp only [cube,ite_not,n]
    _ ≤ ∑ x ∈ active b n, 2*fourier.attenuated a n x w :=
      sum_le_sum (fun x _ => cube_le p (by unfold n; omega) ne x)
    _ < ε := by rw [← mul_sum]; unfold n; linarith

end
end ConjectureLab.Collatz.Route
