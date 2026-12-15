module

public import ConjectureLab.CollatzProfileFixed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two limits of the integer profile
-/

@[expose] public section
namespace ConjectureLab.Collatz.Profiles

open Finset Filter Partners Frontier Savings Spectrum DyadicMin Increments InverseMass Periods
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

theorem left_limit (p : 0 < n) (a : InjectiveOrbit n) :
    Tendsto (profile n) atBot (nhds 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b l
    exact Eventually.of_forall fun c => l.trans (profile_pos n c)
  intro b l
  obtain ⟨m,r⟩ := small_fraction l
  obtain ⟨K,h⟩ := deficit_bound a m
  filter_upwards [eventually_le_atBot (-(K:ℤ))] with c e
  refine lt_of_le_of_lt (le_of_tendsto (fixed_limit p c) ?_) r
  filter_upwards [(odd_tends p).eventually (eventually_ge_atTop K)] with i f
  exact h i _ (by unfold depth; omega)

theorem right_limit (p : 0 < n) : Tendsto (profile n) atTop (nhds (summit n)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε l
  obtain ⟨B,K,a⟩ := uniform_error p (half_pos l)
  filter_upwards [eventually_ge_atTop (K:ℤ)] with c e
  have f := (fixed_limit p c).sub (summit_tendsto p)
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (le_of_tendsto f.abs ?_) (half_lt_self l)
  filter_upwards [eventually_ge_atTop B] with i b
  exact (a i b (depth n i c) (by unfold depth; omega)).le

theorem profile_exact (h : Follows z b) (l : b < d) :
    profile z d = 1 - ((z:ℝ) - correction d z) * survival z := by
  obtain ⟨x,a⟩ := opt_at (show 0 < d by omega) h.unit
  have s : Source z d x := ⟨a.odd,h.bottom l a,0,_,a.path.1,by simp [a.path.2,oddSteps]⟩
  rw [profile,(source_spec (by have := h.unit; omega : 0 < z) _).unique s]
  exact mark_eq a

theorem summit_exact (h : Follows z b) :
    summit z = 1 - residual z * survival z := by
  have p : 0 < z := by have := h.unit; omega
  have r := (right_limit p).comp (tendsto_natCast_atTop_atTop (R:=ℤ))
  refine tendsto_nhds_unique r ?_
  have a := ((correction_limit h.unit).const_sub (z:ℝ)).mul_const (survival z)
  exact (a.const_sub 1).congr' ((eventually_gt_atTop b).mono fun _ l => (profile_exact h l).symm)

end
end ConjectureLab.Collatz.Profiles
