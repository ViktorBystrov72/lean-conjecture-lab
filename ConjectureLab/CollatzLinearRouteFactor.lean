module

public import ConjectureLab.CollatzLinearRouteSuffix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Charging the weight of one stopped packet
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearRoute

open Finset Route Real
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t l d r : ℕ} {a : Bool} {w v u : List Bool}
variable {e f : List ℤ} {z : ℝ}
theorem last_jump (p : 0 < v.length) (l : v.length ≤ n)
    (g : trail (digits n x v) = 0) (q : ¬visible h (bottom n x v)) :
    fourier.path n x v ≤ (1/4:ℝ)^h := by
  induction v using List.reverseRecOn with
  | nil => simp at p
  | append_singleton v c _ =>
    rw [List.length_append,List.length_singleton] at l
    rw [digits_append,digits,digits,trail_last] at g
    have ne : carry (n-v.length) (ancestor n x v) c ≠ 0 := by
      intro a
      simp [a] at g
    rw [bottom,List.length_append,List.length_singleton,ancestor_append,ancestor,ancestor,
      show n-(v.length+1)=n-v.length-1 by omega] at q
    rw [Kernel.path_append,Kernel.path,Kernel.path,mul_one]
    exact (mul_le_of_le_one_left (fourier.low _ _) (fourier.bounds _ _ _).2).trans
      (jump_weight (by omega) ne (le_of_not_gt q))

theorem unpack (k : u.length = j) (g : trail (digits n y (v++u)) = j) :
    digits n y (v++u) = digits n y v ++ List.replicate j 0 ∧ trail (digits n y v) = 0 := by
  rw [digits_append] at g ⊢
  have d := (digits_length (n-v.length) (ancestor n y v) u).trans k
  obtain ⟨p,q⟩ := trail_split (g.trans d.symm)
  rw [d] at p
  rw [p]
  exact ⟨rfl,q⟩

theorem factor (l : v.length = h) (k : u.length = j) (p : j < 2^h) (hl : 4 ≤ h)
    (g : trail (digits (n+j+h) y (v++u)) = j) :
    fourier.path (n+j+h) y (v++u) ≤ cost n (ancestor (n+j+h) y (v++u)) h v
      (digits (n+j+h) y v) j u := by
  obtain ⟨f,q⟩ := unpack k g
  rw [cost]
  by_cases s : visible h (bottom (n+j+h) y v)
  · have a := Candidate.make l k p f ((digits_length _ _ _).trans l) rfl s
    rw [matchCost,ite_eq_left a]
    exact (fourier.bounds _ _ _).2.trans (le_add_of_nonneg_left (by positivity))
  rw [Kernel.path_append]
  apply (mul_le_of_le_one_right (fourier.bounds _ _ _).1 (fourier.bounds _ _ _).2).trans
  apply (last_jump (by omega) (by omega) q s).trans
  apply le_add_of_nonneg_right
  unfold matchCost
  split <;> positivity

end
end ConjectureLab.Collatz.LinearRoute
