module

public import ConjectureLab.CollatzLinearRouteForward
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering the lower carries from a short description
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearRoute

open Finset Route Real
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t l d r : ℕ} {a : Bool} {w v u : List Bool}
variable {e f : List ℤ} {z : ℝ}
theorem split_lower (l : size (digits n x w) ≤ w.length) :
    ∃ u v : List Bool, w = u++v ∧ size (digits (n-u.length) (ancestor n x u) v) = v.length := by
  let e := digits n x w
  let u := w.take (w.length-size e)
  let v := w.drop (w.length-size e)
  have t : u++v=w := List.take_append_drop ..
  have d : v.length = size e := by unfold v; rw [List.length_drop]; change size e ≤ w.length at l; omega
  have a : trail e < size e := by unfold size; have := readout_min (trail e); omega
  have g : trail (digits n x (u++v)) = trail e := by rw [t]
  rw [digits_append] at g
  have q := (run_test (by rw [digits_length,d]; exact a)).mp g
  exact ⟨u,v,t.symm,by rw [size,q,d]; rfl⟩

theorem prefix_code (l : size e=e.length) (g : ∀ i ∈ e, i ∈ alphabet)
    (a : f ∈ codes d) : e.reverse++f ∈ codes (readout (trail e)+d) := by
  let j := trail e
  let h := readout j
  let u := e.take h
  let v := e.drop h
  have w : u++v=e := List.take_append_drop ..
  have r : h+j=e.length := l
  have t : u.length=h := List.length_take.trans (min_eq_left (by omega))
  have p : v.length=j := by unfold v; rw [List.length_drop]; omega
  have z : trail (u++v)=v.length := by rw [w,p]
  have q : e.reverse=List.replicate j 0 ++ u.reverse := by
    calc
      _ = (u++v).reverse := congrArg List.reverse w.symm
      _ = _ := by rw [List.reverse_append,(trail_split z).1,List.reverse_replicate,p]
  rw [q]
  apply prepend_valid (by have := readout_min (trail e); omega) (readout_pow _) (by
    rw [List.length_reverse]; exact t) _ a
  intro i hi
  apply g
  rw [← w]
  exact List.mem_append_left _ (List.mem_reverse.mp hi)

end
end ConjectureLab.Collatz.LinearRoute
