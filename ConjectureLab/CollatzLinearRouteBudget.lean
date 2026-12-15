module

public import ConjectureLab.CollatzLinearRouteSelection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Common clocks with linear cost and bounded inverse exponents
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearRoute

open Finset Route Real
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t l d r : ℕ} {a : Bool} {w v u : List Bool}
variable {e f : List ℤ} {z : ℝ}
theorem full_words :
    ∃ C : ℕ, 0 < C ∧ ∀ b : ℕ, 128 ≤ b → ∃ w : List Bool, w.length=C*b ∧ Full b w := by
  obtain ⟨C,c,h⟩ := cubes (by norm_num : (0:ℝ) < 1/13)
  refine ⟨C,c,?_⟩
  intro b p
  obtain ⟨w,a,g⟩ := h b p
  have v : b ≤ C*b := Nat.le_mul_of_pos_left _ c
  have ne : w ≠ [] := by rintro rfl; simp at a; omega
  exact ⟨w,a,full ne g⟩

theorem adjustable (g : Full b w) (ne : w ≠ []) (p : n ≤ 3*b)
    (l : width w+4 ≤ t) (u : t ≤ width w+56) :
    Covers n (3*w.length+1) t := by
  intro y hy
  obtain ⟨r,v,q,hv,e⟩ := offset_residue ne hy n
  obtain ⟨x,hx,z⟩ := g _ hv
  have h : 27^(b+w.length)*3 = 3^(3*(b+w.length)+1) := by
    rw [pow_succ,pow_mul]
    rfl
  rw [h] at z
  have a := z.of_dvd (pow_dvd_pow 3 (by omega : n+(3*w.length+1) ≤ 3*(b+w.length)+1))
  have := arrival_time ne
  have f := ordered (s:=3) (R:=t-(rise w+r)) ne q (by omega) (by omega) x hx
  rw [Nat.add_sub_of_le (by omega)] at f
  exact ⟨_,f,((a.mul_left (2^r)).add_left (3^(3*w.length))).trans e⟩

theorem budgets :
    ∃ C : ℕ, ∀ b : ℕ, 128 ≤ b → ∃ d t, t ≤ C*b ∧ Budget b d t := by
  obtain ⟨C,c,g⟩ := full_words
  refine ⟨168*C,?_⟩
  intro b p
  obtain ⟨w,a,f⟩ := g b p
  have l : b ≤ w.length := a.symm ▸ Nat.le_mul_of_pos_left _ c
  obtain ⟨h,q⟩ := width_bounds w
  have ne : w ≠ [] := by rintro rfl; simp at l; omega
  refine ⟨3*w.length+1,width w+4,?_,by omega,by omega,f.covers ne (by omega)⟩
  rw [mul_assoc,← a]
  omega

end
end ConjectureLab.Collatz.LinearRoute
