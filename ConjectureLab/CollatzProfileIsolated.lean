module

public import ConjectureLab.CollatzProfileUniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergent samples away from the ends have an eventually constant value
-/

@[expose] public section
namespace ConjectureLab.Collatz.Profiles

open Finset Filter Partners Frontier Savings Spectrum DyadicMin Increments InverseMass Periods
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

variable {l : ℝ}

theorem separate {r : ℝ} (h : l ≠ r) :
    ∃ ε, 0 < ε ∧ ∀ x y : ℝ, dist x l < ε → dist y r < ε → x ≠ y := by
  have e := dist_pos.mpr h
  refine ⟨dist l r / 2,half_pos e,?_⟩
  rintro x _ a b rfl
  rw [dist_comm x l] at a
  exact (dist_triangle l x r).not_gt ((add_lt_add a b).trans_eq (add_halves _))

theorem isolate (p : 0 < n) (a : InjectiveOrbit n) (b : 0 < l) (s : l ≠ summit n) :
    ∀ᶠ z in nhds l, ∀ c, z = profile n c → z = l := by
  obtain ⟨d,h,diff⟩ := separate s
  obtain ⟨u,f⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (right_limit p) d h)
  obtain ⟨v,g⟩ := eventually_atBot.mp ((left_limit p a).eventually (gt_mem_nhds (half_pos b)))
  have r : ∀ᶠ z in nhds l, ∀ c ∈ Icc v u, z = profile n c → z = l := by
    apply (eventually_all_finset _).mpr
    intro c _
    by_cases w : l = profile n c
    · exact Eventually.of_forall fun z e => e.trans w.symm
    exact (eventually_ne_nhds w).mono fun _ e q => (e q).elim
  have e : ∀ᶠ z in nhds l, dist z l < d := Metric.ball_mem_nhds _ h
  filter_upwards [r,e,lt_mem_nhds (half_lt_self b)] with z k t m c eq
  by_cases i : c ≤ v
  · exact (lt_asymm m (eq.trans_lt (g c i))).elim
  by_cases j : u ≤ c
  · exact (diff z _ t (f c j) eq).elim
  exact k c (mem_Icc.mpr ⟨le_of_not_ge i,le_of_not_ge j⟩) eq

theorem isolated_limit (p : 0 < n) (a : InjectiveOrbit n) {I D : ℕ → ℕ}
    (r : Tendsto I atTop atTop) (b : 0 < l) (s : l ≠ summit n)
    (h : Tendsto (fun j => portion (D j) (orbit shortcut (I j) n)) atTop (nhds l)) :
    ∀ᶠ j in atTop, profile n ((D j:ℤ)-oddSteps (I j) n) = l := by
  filter_upwards [((translated p a r).mp h).eventually (isolate p a b s)] with j e
  exact e _ rfl

end
end ConjectureLab.Collatz.Profiles
