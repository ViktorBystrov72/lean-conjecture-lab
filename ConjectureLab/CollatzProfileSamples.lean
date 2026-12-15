module

public import ConjectureLab.CollatzProfileIsolated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Which values can occur at targets tending to infinity off the cycles?
-/

@[expose] public section
namespace ConjectureLab.Collatz.Profiles

open Finset Filter Partners Frontier Savings Spectrum DyadicMin Increments InverseMass Periods
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

variable {l : ℝ}

/-- The depths are unrestricted and do not need to increase. -/
def LimitValue (l : ℝ) : Prop :=
  ∃ Y D : ℕ → ℕ, Tendsto Y atTop atTop ∧ (∀ i, Y i ∉ periodicPoints) ∧
    Tendsto (fun i => portion (D i) (Y i)) atTop (nhds l)

theorem zero_value : LimitValue 0 := by
  refine ⟨fun i => 3*(i+1),fun _ => 0,tendsto_atTop.mpr ?_,?_,?_⟩
  · intro B
    filter_upwards [eventually_ge_atTop B] with i h
    omega
  · exact fun i q => cycle_unit (by omega : 0 < 3*(i+1)) q (dvd_mul_right 3 _)
  simp only [portion,dvd_mul_right,↓reduceIte]
  exact tendsto_const_nhds

theorem LimitValue.nonneg (h : LimitValue l) : 0 ≤ l := by
  obtain ⟨Y,D,_,_,a⟩ := h
  exact ge_of_tendsto a (Eventually.of_forall fun _ => portion_nonneg _ _)

theorem of_orbit (a : InjectiveOrbit n) {D : ℕ → ℕ}
    (h : Tendsto (fun i => portion (D i) (orbit shortcut i n)) atTop (nhds l)) :
    LimitValue l :=
  ⟨_,D,tendsto_height a,fun i => off_cycle (a.tail i),h⟩

theorem of_profile (p : 0 < n) (a : InjectiveOrbit n) (c : ℤ) :
    LimitValue (profile n c) :=
  of_orbit (D:=fun i => depth n i c) a (fixed_portion p c)

theorem of_summit (p : 0 < n) (a : InjectiveOrbit n) : LimitValue (summit n) := by
  apply of_orbit (D:=fun i => oddSteps i n+i) a
  apply (translated (I:=id) (D:=fun i => oddSteps i n+i) p a tendsto_id).mpr
  apply (right_limit p).comp
  simpa using (tendsto_natCast_atTop_atTop (R:=ℤ))

theorem sample_times {Y : ℕ → ℕ} (high : Tendsto Y atTop atTop)
    (e : ∃ᶠ i in atTop, ∃ t, orbit shortcut t n = Y i) :
    ∃ f I : ℕ → ℕ, Tendsto f atTop atTop ∧ Tendsto I atTop atTop ∧
      ∀ j, orbit shortcut (I j) n = Y (f j) := by
  obtain ⟨f,b,h⟩ := extraction_of_frequently_atTop e
  choose I r using h
  refine ⟨f,I,b.tendsto_atTop,tendsto_atTop.mpr ?_,r⟩
  intro A
  obtain ⟨B,s⟩ := late_time n A
  filter_upwards [(high.comp b.tendsto_atTop).eventually (eventually_ge_atTop B)] with j l
  exact s _ l _ (r j)

end
end ConjectureLab.Collatz.Profiles
