module

public import ConjectureLab.CollatzRecordStepSharp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# One finite list for a prefix of positive starts

Fix n before considering any orbit. The same first record and
the same list of triples work for every escaping start in [1,n].
The minimum of a successful return is farther out on that orbit.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace RecordSteps

noncomputable section

open Periods Filter
open Markers (Record Near)

variable {p u q v r w n m j i k l x y : ℕ}

theorem first_cap (s : CurveBounds.Sharp) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ p u, First n p u →
      (Markers.cap p u:ℝ) ≤ (4*(3*(n:ℝ)+1))^(2+δ) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (s.caps hd)
  filter_upwards [large_first K,first_period s hd] with n t a
  intro p u f
  rcases f.dichotomy with b|b
  · have r : (Markers.cap p u:ℝ) ≤ p*(3*(n:ℝ)+1) := by exact_mod_cast b
    refine (r.trans (mul_le_mul_of_nonneg_right (a p u f).le (by positivity))).trans ?_
    apply le_trans _ (Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ 2*(3*n+1))
      (by linarith only [Nat.cast_nonneg (α:=ℝ) n] : 2*(3*(n:ℝ)+1) ≤ 4*(3*n+1))
      (by positivity : 0 ≤ 2+δ))
    rw [show (2:ℝ)+δ=1+δ+1 by ring,
      Real.rpow_add (by positivity : (0:ℝ)<2*(3*n+1)) (1+δ) 1, Real.rpow_one]
    exact le_of_eq (by ring)
  · have r : (p:ℝ) ≤ 4*(3*n+1) := by exact_mod_cast b.le
    apply le_trans _ (Real.rpow_le_rpow (by positivity) r (by positivity : 0 ≤ 2+δ))
    linarith only [hK p (t p u f) u f.recd.gap,Nat.cast_nonneg (α:=ℝ) (Markers.cap p u)]

def Common (n p u : ℕ) : Prop :=
  ∀ x, 0 < x → x ≤ n → InjectiveOrbit x →
    ∃ m ≤ Markers.cap p u, 3*n+1 ≤ 2*(m+1) ∧ n < m ∧ ∃ j ≤ p, ∃ l ≤ p,
      Markers.good p u m j l = true ∧ InjectiveOrbit m ∧ ∃ i, orbit shortcut i x = m

theorem First.common (f : First n p u) : Common n p u := by
  intro x px le inj
  obtain ⟨m,lt,j,hj,l,hl,yes,esc,hit⟩ :=
    Markers.escaping_minimum px inj (f.covers le)
  have low := f.minimum (Markers.good_iff.mp yes).1
  have big : n < m := by
    by_contra! bad
    have ex : x = 1 := by omega
    subst x
    exact (by decide : 0 ≠ 2) (inj (show orbit shortcut 0 1 = orbit shortcut 2 1 by rfl))
  exact ⟨m,lt,low,big,j,hj,l,hl,yes,esc,hit⟩

theorem First.empty (f : First n p u) (fail : Markers.search p u = false)
    (px : 0 < x) (hx : x ≤ n) : ¬InjectiveOrbit x :=
  Markers.empty f.recd.gap fail px ((Markers.near_iff f.recd.gap).mp (f.covers hx))

theorem simultaneous (pn : 0 < n) :
    ∃ p u, First n p u ∧ p < 32*(2*(3*n+1))^15 ∧
      Markers.cap p u ≤ 6*(4*(3*n+1))^16 ∧ Common n p u := by
  obtain ⟨p,u,f⟩ := first_exists pn
  exact ⟨p,u,f,f.period,f.cap,f.common⟩

theorem simultaneous_sharp (s : CurveBounds.Sharp) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ p u, First n p u ∧ (p:ℝ) < 2*(2*(3*(n:ℝ)+1))^(1+δ) ∧
      (Markers.cap p u:ℝ) ≤ (4*(3*(n:ℝ)+1))^(2+δ) ∧ Common n p u := by
  filter_upwards [first_period s hd,first_cap s hd,eventually_gt_atTop 0] with n a b pn
  obtain ⟨p,u,f⟩ := first_exists pn
  exact ⟨p,u,f,a p u f,b p u f,f.common⟩

end
end RecordSteps
end ConjectureLab.Collatz
