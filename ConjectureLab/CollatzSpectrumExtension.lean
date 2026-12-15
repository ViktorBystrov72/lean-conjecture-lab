module

public import ConjectureLab.CollatzSpectrumFloor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extending a local maximal row past the cutoff
-/

@[expose] public section
namespace ConjectureLab.Collatz.Spectrum

open Finset Filter Partners Frontier Savings
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


theorem local_source (pn : 0 < n) :
    ∃ w, w ≤ n*3^degree n ∧ Same (orbit grow (degree n) n) w := by
  rcases local_top pn with a|⟨w,h⟩
  · rw [a]
    exact ⟨n,by simp,Same.refl _⟩
  obtain ⟨l,f,_⟩ := mem_row.mp h
  exact ⟨w,l.le,f⟩

theorem Floor.extend {M : ℕ} (h : Floor M) (pn : 0 < n) (m : ¬ReachesOne step n)
    (p : 0 < d) (c : (3*M+1)^d*n < (3*M)^d*B) :
    (row n B (degree n+d)).Nonempty := by
  obtain ⟨w,l,f⟩ := local_source pn
  have pw := f.pos (positive pn _)
  refine ⟨orbit grow d w,mem_row.mpr ⟨?_,by rw [grow_add]; exact f.iterate _,fun _ =>
    unit_at pw p⟩⟩
  apply Nat.lt_of_mul_lt_mul_left (a := M^d)
  have a := (h.growth pw (partner_miss pn m f) d).trans
    (Nat.mul_le_mul_left _ l)
  rw [mul_pow] at c
  rw [pow_add]
  linarith only [a,Nat.mul_lt_mul_of_pos_right c
    (by positivity : 0 < 3^degree n)]

theorem at_next (h : Floor n) (pn : 0 < n) (m : ¬ReachesOne step n) :
    (row n (n+1) (degree n+2)).Nonempty := by
  have a : 1 ≤ n := pn
  refine h.extend pn m (by decide) ?_
  nlinarith only [pn,Nat.mul_le_mul_left n a]

theorem next_fails (h : Floor n) (pn : 0 < n) (m : ¬ReachesOne step n) :
    ¬OrderAtMost (count n (n+1)) (degree n+1) := by
  obtain ⟨w,a⟩ := at_next h pn m
  intro r
  have := order_iff.mp r a
  omega

end
end ConjectureLab.Collatz.Spectrum
