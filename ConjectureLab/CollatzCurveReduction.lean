module

public import ConjectureLab.CollatzCurveScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A conditional reduction at every exponent above one half

A power bound on the dyadic harmonic sums would suffice for
a finite reduction under the sharp approximation hypothesis.
The proof does not supply the power bound or a numerical cutoff.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CurveBounds

noncomputable section

open Periods Filter CycleRows OddMass

variable {n p d j k : ℕ} {δ β : ℝ}

/-- A big-O estimate on the powers of two alone. -/
def PowerBound (β : ℝ) :=
  ∃ M : ℝ, ∀ᶠ j : ℕ in atTop, scaledRow β (2^j) ≤ M

theorem scaled_nonneg (β : ℝ) (d : ℕ) : 0 ≤ scaledRow β d :=
  mul_nonneg (by positivity) (row_nonneg _)

theorem PowerBound.weaken (b : PowerBound β) {γ : ℝ} (lt : γ < β) : Decays γ := by
  obtain ⟨M,high⟩ := b
  have grow := (tendsto_natCast_atTop_atTop (R := ℝ)).comp dyadic_depth
  have lim := ((tendsto_rpow_neg_atTop (sub_pos.mpr lt)).comp grow).mul_const M
  rw [zero_mul] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun _ => scaled_nonneg _ _)
  filter_upwards [high] with j a
  let d := (2:ℕ)^j
  have pd : (0:ℝ) < d := by exact_mod_cast Nat.two_pow_pos j
  have eq : scaledRow γ d = (d:ℝ)^(-(β-γ)) * scaledRow β d := by
    rw [scaledRow,scaledRow,← mul_assoc,← Real.rpow_add pd,show -(β-γ)+β = γ by ring]
  exact eq.trans_le (mul_le_mul_of_nonneg_left a (by positivity))

theorem Sharp.bounded (h : Sharp) (r : Decays β) (hb : 1/2 < β) :
    ∃ k, BoundedDepth k := by
  let δ := β-1/2
  have pd : 0 < δ := sub_pos.mpr hb
  have rate : 1-(2+δ)⁻¹ ≤ β := by
    rw [sub_le_comm,← one_div,le_div_iff₀ (by positivity)]
    unfold δ
    nlinarith [sq_nonneg (β-1/2)]
  exact r.bound pd.le rate (h.below pd)

theorem finite_iff (a : NoEscape) (h : BoundedDepth k) :
    CollatzConjecture ↔ FiniteTest k := by
  refine ⟨fun all => check_of_reach (fun y e _ => all y e),?_⟩
  intro f n pos
  obtain ⟨i,r,pr,e⟩ := (repeated_iff_cycle n).mp (a n pos)
  let y := orbit shortcut i n
  have py : 0 < y := shortcut_positive pos i
  obtain ⟨p,u,c⟩ := InverseMass.has_circuit (show y ∈ periodicPoints from ⟨r,pr,e⟩)
  have l := (first_iff_lap y p).mp ⟨py,c.pos,c.path.1,c.least⟩
  exact reachesOne_of_shortcut_meeting (n := n) (m := y) (k := i) (l := 0) rfl
    (lap_reaches l (h y p l) f)

theorem Sharp.reduction (h : Sharp) (b : PowerBound β) (hb : 1/2 < β) :
    NoEscape ∧ ∃ k, BoundedDepth k ∧ (CollatzConjecture ↔ FiniteTest k) := by
  let γ := (β + 1/2)/2
  have hg : 1/2 < γ := by unfold γ; linarith
  have r : Decays γ := b.weaken (by unfold γ; linarith)
  have ne := r.no_escape (by linarith)
  obtain ⟨k,l⟩ := h.bounded r hg
  exact ⟨ne,k,l,finite_iff ne l⟩

end
end CurveBounds
end ConjectureLab.Collatz
