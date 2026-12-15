module

public import ConjectureLab.CollatzIncrementDepth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vanishing at arbitrary moving depths on an injective trajectory
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open InverseMass Periods

theorem late_unit (p : 0 < n) : ∀ᶠ i in atTop, ¬3 ∣ orbit shortcut i n := by
  obtain ⟨i,u⟩ := unit_tail p
  filter_upwards [eventually_ge_atTop i] with t l
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [shortcut_orbit_add]
  exact unit_orbit u j

theorem small_fraction {c : ℝ} (h : 0 < c) : ∃ m : ℕ, 1/(m+1:ℝ) < c := by
  obtain ⟨m,e⟩ := exists_nat_gt (1/c)
  refine ⟨m,?_⟩
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ h] at e
  linarith only [h,e]

theorem moving_zero (p : 0 < n) (a : InjectiveOrbit n) (f : ℕ → ℕ) :
    Tendsto (fun i => relative n i (f i)) atTop (nhds 0) ↔
      Tendsto (fun i => oddSteps i n - f i) atTop atTop := by
  constructor
  · intro h
    apply tendsto_atTop.mpr
    intro k
    obtain ⟨c,g,B,b⟩ := bounded_deficit p k
    filter_upwards [eventually_ge_atTop B,h.eventually (gt_mem_nhds g)] with i l e
    have v : ¬oddSteps i n ≤ f i+k := fun r => not_lt_of_ge (b i l _ r) e
    omega
  intro h
  apply tendsto_order.mpr
  constructor
  · intro b l
    exact (late_unit p).mono fun i u => l.trans_le (relative_nonneg u (f i))
  intro c l
  obtain ⟨m,g⟩ := small_fraction l
  obtain ⟨K,b⟩ := deficit_bound a m
  filter_upwards [h.eventually (eventually_ge_atTop (K+1))] with i e
  change K+1 ≤ oddSteps i n - f i at e
  exact (b _ _ (by omega)).trans_lt g

theorem moving_lower (p : 0 < n) (a : InjectiveOrbit n) (f : ℕ → ℕ) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ relative n i (f i)) ↔
      ∃ k, ∀ᶠ i in atTop, oddSteps i n ≤ f i+k := by
  constructor
  · rintro ⟨c,g,h⟩
    obtain ⟨m,l⟩ := small_fraction g
    obtain ⟨K,b⟩ := deficit_bound a m
    refine ⟨K,?_⟩
    filter_upwards [h] with i e
    by_contra! r
    exact l.not_ge (e.trans (b _ _ r.le))
  rintro ⟨k,h⟩
  obtain ⟨c,g,B,b⟩ := bounded_deficit p k
  exact ⟨c,g,(h.and (eventually_ge_atTop B)).mono fun i e => b i e.2 _ e.1⟩

theorem along_diagonal (p : 0 < n) (a : InjectiveOrbit n) :
    Tendsto (fun i => diagonal (orbit shortcut i n)) atTop (nhds 0) ↔
      Tendsto (fun i => oddSteps i n - orbit shortcut i n) atTop atTop := by
  rw [← moving_zero p a (fun i => orbit shortcut i n)]
  exact tendsto_congr' ((late_unit p).mono fun _ u => diag_eq u)

end
end ConjectureLab.Collatz.Increments
