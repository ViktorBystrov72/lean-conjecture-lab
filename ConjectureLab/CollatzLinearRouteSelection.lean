module

public import ConjectureLab.CollatzLinearRouteFinish
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choosing a common word of exactly linear length
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearRoute

open Finset Route Real
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t l d r : ℕ} {a : Bool} {w v u : List Bool}
variable {e f : List ℤ} {z : ℝ}
theorem choose_widths (A : Rates) {ε : ℝ} (e : 0 < ε) :
    ∃ C : ℕ, 0 < C ∧ ∀ b : ℕ, 128 ≤ b → ∃ w : List Bool,
      w.length = C*b ∧
      (∑ x ∈ active b (b+w.length), fourier.attenuated A (b+w.length) x w) < ε := by
  obtain ⟨i,hi⟩ := exists_pow_lt_of_lt_one e A.lt
  obtain ⟨j,β,γ,s⟩ := shares A
  have g : 2 ≤ (2:ℕ)^(i+1+j) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : 1 ≤ i+1+j)
  refine ⟨2^(i+1+j)-1,by omega,?_⟩
  intro b p
  let n := 2^(i+1+j)*b
  obtain ⟨w,hw,q⟩ := fourier.select A b n
  have l : 2*b ≤ n := Nat.mul_le_mul_right _ g
  have m := mem_flips.mp hw
  refine ⟨w,by rw [Nat.sub_mul,one_mul]; exact m,?_⟩
  rw [show b+w.length = n by omega]
  exact lt_of_le_of_lt (q.trans (s.profile p i)) hi

theorem cubes {ε : ℝ} (e : 0 < ε) :
    ∃ C : ℕ, 0 < C ∧ ∀ b : ℕ, 128 ≤ b → ∃ w : List Bool,
      w.length = C*b ∧
      (∑ x ∈ range (27^(b+w.length)), cube b (b+w.length) x w) < ε := by
  obtain ⟨A,p⟩ := penalty
  obtain ⟨C,c,s⟩ := choose_widths A (show 0 < ε/2 by positivity)
  refine ⟨C,c,?_⟩
  intro b h
  obtain ⟨w,l,r⟩ := s b h
  refine ⟨w,l,?_⟩
  have v : b ≤ C*b := Nat.le_mul_of_pos_left _ c
  have ne : w ≠ [] := by rintro rfl; simp at l; omega
  let n := b+w.length
  calc
    _ = ∑ x ∈ active b n, product n x w ^ 3 := by
      rw [active,sum_filter]
      simp only [cube,ite_not,n]
    _ ≤ ∑ x ∈ active b n, 2*fourier.attenuated A n x w :=
      sum_le_sum (fun x _ => cube_le p (by unfold n; omega) ne x)
    _ < ε := by rw [← mul_sum]; unfold n; linarith

end
end ConjectureLab.Collatz.LinearRoute
