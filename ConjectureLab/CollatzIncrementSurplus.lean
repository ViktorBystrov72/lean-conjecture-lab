module

public import ConjectureLab.CollatzIncrementAscent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common limit for all depths with unbounded surplus
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open InverseMass Periods

theorem uniform_error (p : 0 < n) {c : ℝ} (e : 0 < c) :
    ∃ B K, ∀ i ≥ B, ∀ d ≥ oddSteps i n + K,
      |relative n i d - share (orbit shortcut i n)| < c := by
  obtain ⟨B,b,l,h⟩ := late_base p 0
  obtain ⟨m,a⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (correction_limit h.unit) c e)
  refine ⟨B,m,fun i r d q => ?_⟩
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le r
  rw [oddSteps_add B] at q
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show oddSteps s (orbit shortcut B n) ≤ d by omega)
  have g := a k (by omega)
  rw [Real.dist_eq] at g
  rw [relative,shortcut_orbit_add B]
  exact (h.error_bound (d:=k) (by omega) s).trans_lt g

theorem surplus_limit (p : 0 < n) {I D : ℕ → ℕ} (h : Tendsto I atTop atTop)
    (l : Tendsto (fun j => D j - oddSteps (I j) n) atTop atTop) :
    Tendsto (fun j => relative n (I j) (D j)) atTop (nhds (summit n)) := by
  apply Metric.tendsto_nhds.mpr
  intro c e
  have g := half_pos e
  obtain ⟨B,K,a⟩ := uniform_error p g
  have f := Metric.tendsto_nhds.mp ((summit_tendsto p).comp h) _ g
  filter_upwards [h.eventually (eventually_ge_atTop B),
    l.eventually (eventually_ge_atTop (K+1)),f] with j b w r
  change K+1 ≤ D j - oddSteps (I j) n at w
  have m := a (I j) b (D j) (by omega)
  rw [← Real.dist_eq] at m
  exact lt_of_le_of_lt (dist_triangle _ (share (orbit shortcut (I j) n)) _)
    ((add_lt_add m r).trans_eq (add_halves c))

theorem diagonal_surplus (p : 0 < n) {I : ℕ → ℕ} (h : Tendsto I atTop atTop)
    (l : Tendsto (fun j => orbit shortcut (I j) n - oddSteps (I j) n) atTop atTop) :
    Tendsto (fun j => diagonal (orbit shortcut (I j) n)) atTop (nhds (summit n)) := by
  refine (surplus_limit p (D:=fun j => orbit shortcut (I j) n) h l).congr' ?_
  exact (h.eventually (late_unit p)).mono fun _ u => (diag_eq u).symm

end
end ConjectureLab.Collatz.Increments
