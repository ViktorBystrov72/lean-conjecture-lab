module

public import ConjectureLab.CollatzLinearRouteEncode
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The lower code fixes a single intermediate frequency
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearRoute

open Finset Route Real
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t l d r : ℕ} {a : Bool} {w v u : List Bool}
variable {e f : List ℤ} {z : ℝ}
def label (m x : ℕ) (w : List Bool) := (digits (2*m) x w).reverse.take (m/2)

theorem recover_middle (p : 128 ≤ m) (l : b ≤ m) (a : (u++v).length=m)
    (d : v.length=m/2) (hx : x ∈ active b (2*m)) (hy : y ∈ active b (2*m))
    (e : label m x (u++v) = label m y (u++v)) :
    ancestor (2*m) x u = ancestor (2*m) y u := by
  rw [List.length_append] at a
  have h := (width_bounds v).1
  have q := (mem_active.mp (ancestor_active (w:=u) (by omega) hx)).1
  have r := (mem_active.mp (ancestor_active (w:=u) (by omega) hy)).1
  apply recover (w:=v) (by omega) (by omega) q r
  have cut (z : ℕ) : label m z (u++v) =
      (digits (2*m-u.length) (ancestor (2*m) z u) v).reverse := by
    rw [label,digits_append,List.reverse_append]
    have t : (digits (2*m-u.length) (ancestor (2*m) z u) v).reverse.length=m/2 := by
      rw [List.length_reverse,digits_length,d]
    rw [← t,List.take_left]
  rw [cut,cut] at e
  exact List.reverse_inj.mp e

theorem label_mass (p : 128 ≤ m) (l : b ≤ m) (a : w.length=m) (f : List ℤ) :
    (∑ x ∈ active b (2*m), if label m x w=f then fourier.path (2*m) x w else 0) ≤ 1 := by
  by_cases q : ∃ y ∈ active b (2*m), label m y w=f
  · obtain ⟨y,hy,rfl⟩ := q
    let u := w.take (m-m/2)
    let v := w.drop (m-m/2)
    have r : u++v=w := List.take_append_drop ..
    have d : v.length=m/2 := by unfold v; rw [List.length_drop]; omega
    have s : (u++v).length=m := r ▸ a
    have t := s
    rw [List.length_append] at t
    let z := ancestor (2*m) y u
    let F := fun i : ℕ => if z=i then (1:ℝ) else 0
    have hz : z ∈ active b (2*m-u.length) := ancestor_active (by omega) hy
    calc
      _ ≤ ∑ x ∈ active b (2*m), fourier.path (2*m) x u * F (ancestor (2*m) x u) := by
        apply sum_le_sum
        intro x hx
        rw [← r]
        split
        · rename_i e
          unfold F z
          rw [Kernel.path_append,ite_eq_left (recover_middle p l s d hx hy e).symm,mul_one]
          exact mul_le_of_le_one_right (fourier.bounds _ _ _).1 (fourier.bounds _ _ _).2
        exact mul_nonneg (fourier.bounds _ _ _).1 (by unfold F; split <;> simp)
      _ = 1 := by rw [Kernel.forward _ (by omega)]; simp [F,hz]
  push Not at q
  rw [sum_eq_zero (fun x hx => ite_eq_right (q x hx))]
  exact zero_le_one

end
end ConjectureLab.Collatz.LinearRoute
