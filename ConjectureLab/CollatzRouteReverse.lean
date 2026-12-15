module

public import ConjectureLab.CollatzRouteSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An exponential moment bound in the reverse direction
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

variable {r : ℕ} {z : ℝ}

def payment (r n x : ℕ) (z : ℝ) (w : List Bool) :=
  gain^charge r n x w * z^hits n x w

theorem payment_add (p : 0 < r) (e : chunk (height n x) w = w.length)
    (v : List Bool) (z : ℝ) :
    payment r n x z (w++v) = (gain^readout (height n x)*z^hits n x w) *
      payment (r-w.length) (n-w.length) (ancestor n x w) z v := by
  unfold payment
  rw [charge_add p e,hits_append,pow_add,pow_add]
  ring

theorem reverse (hz : small z) (s : Slice b m r n k) (g : x ∈ active b n) :
    (𝔼 w ∈ flips k, payment r n x z w) ≤ 1 := by
  induction r using Nat.strong_induction_on generalizing n k x with
  | ind r ih =>
    by_cases p : 0 < r
    · let f (w : List Bool) := gain^readout (height n x)*z^hits n x w
      apply (at_stop (s.fits p x) _ f _).trans
      · unfold f
        rw [← mul_expect]
        exact first_decay g hz (Nat.le_of_add_left_le s.depth) (s.fits p x)
      intro u e l
      have a := chunk_pos (height n x) u
      have b := s.depth
      have d := ih (r-u.length) (by omega) (s.rest l) (ancestor_active (w := u) (by omega) g)
      simp only [payment_add p e,← mul_expect]
      have := gain_pos
      have := hz.1
      exact mul_le_of_le_one_right (by positivity) d
    have q : z ≤ 1 := by linarith only [hz.2]
    apply expect_le (has_flips _)
    intro w _
    rw [payment,show r = 0 by omega,no_charge,pow_zero,one_mul]
    exact pow_le_one₀ hz.1 q

theorem charge_bound (s : Slice b m r n w.length) (g : x ∈ active b n) :
    charge r n x w ≤ w.length ∧ charge r n x w ≤ readout (10*m)*hits n x w := by
  induction r using Nat.strong_induction_on generalizing n w x with
  | ind r ih =>
    by_cases p : 0 < r
    · obtain ⟨u,v,rfl,e⟩ := split_word (s.fits p x w (mem_flips.mpr rfl))
      rw [List.length_append] at s
      have h := s.depth
      have pos := chunk_pos (height n x) u
      have d := s.rest (show u.length ≤ u.length + v.length by omega)
      rw [Nat.add_sub_cancel_left] at d
      have a := ih (r-u.length) (by omega) d (ancestor_active (by omega) g)
      have y := readout_mono (by have := height_le n x; have := s.top; omega :
        height n x ≤ 10*m)
      have c := Nat.mul_le_mul_left (readout (10*m)) (chunk_marked g e.le)
      rw [charge_add p e,List.length_append,hits_append,mul_add]
      unfold chunk at e
      omega
    rw [show r = 0 by omega,no_charge]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩

end
end ConjectureLab.Collatz.Route
