module

public import ConjectureLab.CollatzPeakCoverage
public import ConjectureLab.CollatzRecordStepSharp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# How far off the cycle can the sources start?

The interval q-p grows at least as a power of q. A sharp record
allows more than one lap of entry time, and the two inequalities
are equivalent. The optional statement at the end names the
irrationality exponent hypothesis explicitly.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Peaks

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

open Midpoints Periods

variable {S : Set ℕ}

open Markers (Record)
open RecordSteps (Neighbor)

theorem record_half (r : Record p u) (h : 1 < p) : 2*gap p u < Real.log 3 := by
  have a : gap p u ≤ gap 2 1 := by
    rcases eq_or_lt_of_le (show 2 ≤ p by omega) with w|w
    · subst p
      have z : Record 2 1 := by
        refine ⟨by decide,?_⟩
        intro q l v b
        have m := Markers.binary_longer b
        interval_cases q <;> interval_cases v
        decide
      rw [record_unique r z]
    exact (RecordSteps.best r w (RecordSteps.positive.mpr (by decide))).le
  have z := Real.log_lt_log (by norm_num : (0:ℝ)<2^4)
    (by norm_num : (2:ℝ)^4 < 3^3)
  rw [Real.log_pow,Real.log_pow] at z
  norm_num [gap] at a z ⊢
  linarith only [a,z]

theorem sharp_range (a : Neighbor q v p u) (l : 1 < p) :
    Separation.Sharp p u ↔ p < q-p := by
  obtain ⟨r,w,h⟩ := RecordSteps.neighbor a.previous l
  rw [h.sharp_iff]
  have pp := RecordSteps.good a.previous
  have z := RecordSteps.good a.recd
  constructor
  · intro m
    by_contra! le
    have f : q ≤ p+p := by omega
    have e : gap (p+p) (u+u) = 2 * gap p u := by unfold gap; push_cast; ring
    have d : v ≤ u+u := order_odd f (by linarith only [z,e,record_half a.previous l])
    have t := RecordSteps.gap_sub f d
    have k := a.short
    have b := h.shortest (show p+p-q < p by omega) (w := u+u-v)
      (by linarith only [t,e,pp,a.larger])
    linarith only [t,b,e,m,z]
  intro big
  by_contra! le
  have e : gap (p+p) (u+u) = 2 * gap p u := by unfold gap; push_cast; ring
  have t := RecordSteps.gap_sub
    (h.short.le.trans (Nat.le_add_right p p)) (h.low.le.trans (Nat.le_add_right u u))
  have g : 0 < gap (p+p-r) (u+u-w) := by
    apply lt_of_le_of_ne (by linarith only [e,t,le])
    exact (Separation.nonzero (by have := h.short; omega : 0 < p+p-r) (u+u-w)).symm
  have m := a.shortest (show p+p-r < q by omega) g
  linarith only [t,e,h.larger,m]

theorem common_sharp (c : Lap n p) (a : Separation.Sharp p (oddSteps p n)) (l : 1 < p) :
    ∃ z, ∃ t ≤ p+1, Common (pool n p (p+1)) n p z t := by
  obtain ⟨_,_,b⟩ := next_record a.toRecord
  exact common_pool c b ((sharp_range b l).mp a)

theorem common_power (c : Lap n p) (r : Record p (oddSteps p n)) (h : 32*k^15 ≤ p) :
    ∃ z, ∃ t ≤ k, Common (pool n p k) n p z t := by
  obtain ⟨_,_,a⟩ := next_record r
  exact common_pool c a (a.large (h.trans a.short.le))

theorem common_exponent (a : CurveBounds.Sharp) {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ p : ℕ in atTop, ∀ n k : ℕ, Lap n p → Record p (oddSteps p n) →
      2*(k:ℝ)^(1+δ) ≤ p → ∃ z, ∃ t ≤ k, Common (pool n p k) n p z t := by
  obtain ⟨K,w⟩ := eventually_atTop.mp (RecordSteps.short_steps a d)
  filter_upwards [eventually_ge_atTop K] with p le
  intro n k c r b
  obtain ⟨q,v,h⟩ := next_record r
  apply common_pool c h
  by_contra! bad
  have g := w _ (le.trans h.short.le) _ _ _ h
  have t := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (q-p:ℕ))
    (show ((q-p:ℕ):ℝ) ≤ k by exact_mod_cast bad.le) (by positivity : 0 ≤ 1+δ)
  linarith only [g,b,t,show (p:ℝ) < q by exact_mod_cast h.short]

end
end Peaks
end ConjectureLab.Collatz
