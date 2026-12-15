module

public import ConjectureLab.CollatzProfileApproximation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform convergence at every depth after translation by the forward odd count
-/

@[expose] public section
namespace ConjectureLab.Collatz.Profiles

open Finset Filter Partners Frontier Savings Spectrum DyadicMin Increments InverseMass Periods
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

theorem uniform (p : 0 < n) (a : InjectiveOrbit n) {ε : ℝ} (l : 0 < ε) :
    ∀ᶠ i in atTop, ∀ d,
      dist (portion d (orbit shortcut i n)) (profile n ((d:ℤ)-oddSteps i n)) < ε := by
  obtain ⟨c,h⟩ := eventually_atBot.mp ((left_limit p a).eventually (gt_mem_nhds l))
  filter_upwards [row_bound p c.natAbs,
    (odd_tends p).eventually (eventually_ge_atTop c.natAbs)] with i r t d
  rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (portion_le_profile p i d))]
  rcases le_total (oddSteps i n) (d+c.natAbs) with e|e
  · exact (r d e).trans_lt (h _ (by omega))
  exact (sub_le_self _ (portion_nonneg _ _)).trans_lt (h _ (by omega))

theorem translated (p : 0 < n) (a : InjectiveOrbit n)
    {I D : ℕ → ℕ} (r : Tendsto I atTop atTop) {l : ℝ} :
    Tendsto (fun j => portion (D j) (orbit shortcut (I j) n)) atTop (nhds l) ↔
      Tendsto (fun j => profile n ((D j:ℤ)-oddSteps (I j) n)) atTop (nhds l) := by
  have e : Tendsto (fun j => portion (D j) (orbit shortcut (I j) n) -
      profile n ((D j:ℤ)-oddSteps (I j) n)) atTop (nhds 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε h
    filter_upwards [r.eventually (uniform p a h)] with j z
    simpa only [Real.dist_eq,sub_zero] using z (D j)
  constructor
  · intro f
    simpa only [sub_zero,sub_sub_cancel] using f.sub e
  intro f
  simpa only [zero_add,sub_add_cancel] using e.add f

theorem shifted_limit (p : 0 < n) (a : InjectiveOrbit n)
    {I D : ℕ → ℕ} (r : Tendsto I atTop atTop)
    (h : Tendsto (fun j => (D j:ℤ)-oddSteps (I j) n) atTop atBot) :
    Tendsto (fun j => portion (D j) (orbit shortcut (I j) n)) atTop (nhds 0) :=
  (translated p a r).mpr ((left_limit p a).comp h)

end
end ConjectureLab.Collatz.Profiles
