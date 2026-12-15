module

public import ConjectureLab.CollatzLinearRouteCode
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Codes for stopped suffixes and their cost
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearRoute

open Finset Route Real
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t l d r : ℕ} {a : Bool} {w v u : List Bool}
variable {e f : List ℤ} {z : ℝ}
theorem encode_lower (s : Slice b m r n w.length) (g : x ∈ active b n) :
    fee r (digits n x w) ≤ w.length ∧
      ∃ e ∈ codes (fee r (digits n x w)), e.take r = (digits n x w).reverse.take r := by
  induction r using Nat.strong_induction_on generalizing w with
  | ind r ih =>
    by_cases p : 0 < r
    · obtain ⟨u,v,rfl,a⟩ := split_lower (fits_lower s g p)
      rw [List.length_append] at s
      have q := lower_rest s (show v.length ≤ u.length+v.length by omega)
      rw [Nat.add_sub_cancel_right] at q
      let f := digits (n-u.length) (ancestor n x u) v
      have l : f.length=v.length := digits_length ..
      have c : size f=f.length := a.trans l.symm
      have t : readout (trail f) + trail f = v.length := a
      have := size_pos f
      have := s.depth
      have m : ∀ i ∈ f, i ∈ alphabet := digits_mem (by omega) _
      obtain ⟨d,e,he,h⟩ := ih (r-v.length) (by omega) q
      rw [digits_append,fee_append p c,List.length_append]
      change _ ≤ u.length+v.length ∧ _
      rw [l]
      refine ⟨by omega,f.reverse++e,prefix_code c m he,?_⟩
      rw [List.reverse_append,List.take_append,List.take_append,List.length_reverse,l,h]
    rw [show r=0 by omega,fee_zero]
    exact ⟨Nat.zero_le _,[],by simp [codes],rfl⟩

def used (m x : ℕ) (w : List Bool) := fee (m/2) (digits (2*m) x w)

theorem used_pos (p : 128 ≤ m) (x : ℕ) (w : List Bool) : 0 < used m x w :=
  fee_pos (by omega) _

end
end ConjectureLab.Collatz.LinearRoute
