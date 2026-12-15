module

public import ConjectureLab.CollatzLinearRouteOne
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parsing from the lower endpoint until half of a slice is known
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearRoute

open Finset Route Real
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t l d r : ℕ} {a : Bool} {w v u : List Bool}
variable {e f : List ℤ} {z : ℝ}
def size (e : List ℤ) := readout (trail e)+trail e

theorem size_pos (e : List ℤ) : 0 < size e := by
  have := readout_min (trail e)
  unfold size
  omega

theorem last_zeros (l : b+w.length ≤ n) (g : y ∈ active b n) :
    162*trail (digits n y w) ≤ 5*n := by
  let j := trail (digits n y w)
  have d : j ≤ w.length := (trail_le _).trans_eq (digits_length _ _ _)
  let v := w.take (w.length-j)
  let u := w.drop (w.length-j)
  have k : u.length=j := by unfold u; rw [List.length_drop]; omega
  have a : v.length ≤ w.length := List.length_take_le' _ _
  have c : trail (digits n y (v++u)) = j := by
    unfold v u
    rw [List.take_append_drop]
  rw [digits_append] at c
  have q := (digits_length (n-v.length) (ancestor n y v) u).trans k
  have z := (trail_split (c.trans q.symm)).1
  rw [digits_length] at z
  have r := height_max (ancestor_active (w:=v) (by omega) g) _ (zeros_dvd z)
  have s := (width_bounds u).1
  rw [k] at s
  exact s.trans (r.trans ((height_le _ _).trans (by omega)))

theorem fits_lower (s : Slice b m r n w.length) (g : x ∈ active b n) (p : 0 < r) :
    size (digits n x w) ≤ w.length := by
  have := last_zeros s.depth g
  have := log_estimate (trail (digits n x w))
  have := s.large
  have := s.top
  have := s.space p
  unfold size
  omega

theorem run_test (l : j < f.length) : trail (e++f)=j ↔ trail f = j := by
  rw [trail_append]
  split <;> omega

def fee (r : ℕ) (e : List ℤ) : ℕ :=
  if 0 < r then readout (trail e)+fee (r-size e) (e.take (e.length-size e)) else 0
termination_by r
decreasing_by have := size_pos e; omega

theorem fee_zero (e : List ℤ) : fee 0 e=0 := by rw [fee]; simp

theorem fee_pos (p : 0 < r) (e : List ℤ) : 0 < fee r e := by
  rw [fee,ite_eq_left p]
  have := readout_min (trail e)
  omega

theorem fee_append (p : 0 < r) (a : size f = f.length) (e : List ℤ) :
    fee r (e++f) = readout (trail f)+fee (r-f.length) e := by
  have d : trail f < f.length := by
    have := readout_min (trail f)
    unfold size at a
    omega
  have t : size (e++f)=f.length := by rw [size,trail_keep e d,← show
    size f=readout (trail f)+trail f from rfl,a]
  rw [fee,ite_eq_left p,t,trail_keep e d,List.length_append,
    add_tsub_cancel_right,List.take_left]

end
end ConjectureLab.Collatz.LinearRoute
