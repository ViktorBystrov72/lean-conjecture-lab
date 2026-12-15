module

public import ConjectureLab.CollatzRoutePolylog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Almost linear overhead for simultaneous first arrivals
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Partners Positions Fusion

variable {d r s z u X L D B T : ℕ}

open Filter

variable {q A J C K : ℕ}

theorem scaled_cost (a : 0 < s) (e : t ≤ C*s*readout s^J) (K A : ℕ) :
    A*(K+s+s+t) ≤ A*(K+2+C)*readout s^J*s := by
  have p := readout_min s
  have g : 1 ≤ readout s^J := Nat.pow_pos (by omega)
  have k : K ≤ K*readout s^J*s :=
    (Nat.le_mul_of_pos_right _ g).trans (Nat.le_mul_of_pos_right _ a)
  have b := Nat.mul_le_mul_right s g
  rw [mul_assoc,mul_assoc]
  apply Nat.mul_le_mul_left
  linarith only [k,b,e]

/-- A constant multiple of the overhead is still absorbed. -/
theorem simultaneous (p : 0 < q) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ H, (A*H)^q ≤ n^(q+1) ∧ Threshold n H := by
  obtain ⟨C,J,g⟩ := budgets
  obtain ⟨K,h⟩ := threshold
  obtain ⟨N,u⟩ := eventually_atTop.1 (polylog (A*(K+2+C)) J (4*q))
  filter_upwards [eventually_ge_atTop 128,eventually_ge_atTop N,
    eventually_ge_atTop (Tilt.threshold (2*q))] with n l a v
  obtain ⟨s,b,f,w⟩ := ready (by omega : 0 < 2*q) v
  obtain ⟨d,t,c,r⟩ := g s (by omega)
  refine ⟨K+s+s+t,?_,h b w r⟩
  exact (Nat.pow_le_pow_left (scaled_cost (by omega) c K A) _).trans
    (absorb p (by omega) f (u s (by omega)))

theorem triple_time (p : 0 < q) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, n^(q+1) ≤ d^q → Channels n d (2*d) := by
  filter_upwards [simultaneous p 210] with n h
  obtain ⟨H,g,f⟩ := h
  intro d a
  have l := (Nat.pow_le_pow_iff_left p.ne').mp (g.trans a)
  apply f (by omega)
  unfold Routing.clock
  omega

end
end ConjectureLab.Collatz.Route
