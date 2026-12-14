module

public import ConjectureLab.CollatzCurveReduction
public import ConjectureLab.CollatzMarkerTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Nearly quadratic caps for return searches

Use the same separation estimate at positive gaps in the
binary deletion graph. The cap concerns the minimum of a
return. Individual vertices can be much larger.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CurveBounds

noncomputable section

open Periods Filter

variable {p u n : ℕ} {δ : ℝ}

theorem cap_estimate (lo : 3^u < 2^p) (hd : 0 ≤ δ)
    (l : 1 ≤ (p:ℝ)^(1+δ) * |gap p u|) :
    3*(Markers.cap p u : ℝ) ≤ 2*(p:ℝ)^(2+δ) := by
  have lt := Markers.binary_longer lo
  have pp := Nat.zero_lt_of_lt lt
  have hp : (1:ℝ) ≤ p := by exact_mod_cast pp
  have a : 0 < Markers.gap p u := Nat.sub_pos_of_lt lo
  have e : (2:ℝ)^p = Markers.gap p u + (3:ℝ)^u := by
    exact_mod_cast (Nat.sub_add_cancel lo.le).symm
  have f := mul_le_mul_of_nonneg_right l (by positivity : (0:ℝ) ≤ 3^u)
  rw [one_mul,mul_assoc] at f
  have core : (2:ℝ)^p ≤ 2*(p:ℝ)^(1+δ)*Markers.gap p u := by
    have b := f.trans (mul_le_mul_of_nonneg_left (Markers.gap_log lo) (by positivity))
    have c := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) (Markers.gap p u))
      (Real.one_le_rpow hp (by linarith : 0 ≤ 1+δ))
    linarith only [e,c,b]
  have bound : (Markers.cap p u:ℝ) * (3*Markers.gap p u) ≤ u*(2:ℝ)^p := by
    exact_mod_cast (Nat.div_mul_le_self (u*2^p) (3*Markers.gap p u))
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < Markers.gap p u)
  rw [show (2:ℝ)+δ=1+δ+1 by ring,Real.rpow_add (by positivity : (0:ℝ)<p) (1+δ) 1,
    Real.rpow_one]
  have r := mul_le_mul (show (u:ℝ) ≤ p by exact_mod_cast lt.le) core (by positivity)
    (by positivity)
  exact (le_trans (le_of_eq (by ring)) bound).trans (r.trans_eq (by ring))

theorem Sharp.caps (h : Sharp) (hd : 0 < δ) :
    ∀ᶠ p : ℕ in atTop, ∀ u : ℕ, 3^u < 2^p →
      3*(Markers.cap p u : ℝ) ≤ 2*(p:ℝ)^(2+δ) := by
  filter_upwards [h.gap_lower hd] with p l
  exact fun u lo => cap_estimate lo hd.le (l u)

theorem Sharp.escaping (h : Sharp) (hd : 0 < δ) (pn : 0 < n) (inj : InjectiveOrbit n) :
    ∀ᶠ p : ℕ in atTop, ∀ u : ℕ, Markers.Record p u →
      ∃ m : ℕ, 3*(m:ℝ) ≤ 2*(p:ℝ)^(2+δ) ∧ ∃ j ≤ p, ∃ l ≤ p,
        Markers.good p u m j l = true ∧ InjectiveOrbit m ∧
          ∃ s, orbit shortcut s n = m := by
  obtain ⟨q,v,t⟩ := Markers.near_exists n
  filter_upwards [h.caps hd,eventually_gt_atTop q] with p c high
  intro u r
  obtain ⟨m,le,b⟩ := Markers.escaping_minimum pn inj (r.later high t)
  exact ⟨m,(mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr le) (by norm_num : (0:ℝ) ≤ 3)).trans (c u r.gap),b⟩

end
end CurveBounds
end ConjectureLab.Collatz
