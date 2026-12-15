module

public import ConjectureLab.CollatzProfileExtremum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact stabilization of optimal sources and convergence for every signed offset
-/

@[expose] public section
namespace ConjectureLab.Collatz.Profiles

open Finset Filter Partners Frontier Savings Spectrum DyadicMin Increments InverseMass Periods
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

variable {c : ℤ}

def depth (n i : ℕ) (c : ℤ) := ((oddSteps i n : ℤ) + c).toNat

theorem Source.late (h : Source n c x) :
    ∀ᶠ i in atTop, ∃ t, Optimal (depth n i c) t x (orbit shortcut i n) := by
  filter_upwards [h.align.late] with i hi
  obtain ⟨t,m,a⟩ := hi
  exact ⟨t,forward h.odd h.bottom ⟨m,by unfold depth; omega⟩⟩

theorem fixed_limit (p : 0 < n) (c : ℤ) :
    Tendsto (fun i => relative n i (depth n i c)) atTop (nhds (profile n c)) := by
  have h := source_spec p c
  obtain ⟨i,t,a,f⟩ := h.align
  apply (tendsto_add_atTop_iff_nat i).mp
  apply ((tendsto_add_atTop_iff_nat t).mpr (forward_limit h.odd h.bottom)).congr'
  refine Eventually.of_forall fun j => ?_
  obtain ⟨u,v⟩ := aligned_shift a f j
  have r : depth n (i+j) c = oddSteps (t+j) (source n c) := by unfold depth; omega
  dsimp only
  rw [add_comm j i,add_comm j t,r,relative,relative,u]

theorem odd_tends (p : 0 < n) : Tendsto (fun i => oddSteps i n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  obtain ⟨t,e⟩ := odd_clock p k
  filter_upwards [eventually_ge_atTop t] with i l
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [oddSteps_add t,e]
  omega

theorem fixed_portion (p : 0 < n) (c : ℤ) :
    Tendsto (fun i => portion (depth n i c) (orbit shortcut i n)) atTop
      (nhds (profile n c)) :=
  (fixed_limit p c).congr' ((late_unit p).mono fun _ u => (portion_eq _ u).symm)

end
end ConjectureLab.Collatz.Profiles
