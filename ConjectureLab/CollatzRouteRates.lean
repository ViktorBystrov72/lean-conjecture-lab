module

public import ConjectureLab.CollatzRouteWeight
public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balancing the gains and losses in the two directions
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Real

/-- A fixed factor strictly less than one will charge each nonzero carry. -/
structure Rates where
  r : ℝ
  half : 1/2 ≤ r
  lt : r < 1
  z : ℝ
  tiny : small z
  μ : ℝ
  μpos : 0 < μ
  μle : μ ≤ 1
  exponent : z ^ μ = r
  c : ℝ
  cpos : 0 < c
  balance : gain * price ^ c = 1
  κ : ℝ
  κpos : 0 < κ
  last : price ^ κ = r

theorem logarithm {x y : ℝ} (hx : 0 < x) (lx : x < 1) (hy : 0 < y) :
    x^(log y / log x) = y := by
  have h := (log_neg hx lx).ne
  rw [rpow_def_of_pos hx,mul_div_cancel₀ _ h,exp_log hy]

theorem rates {r : ℝ} (h : 1/2 ≤ r) (l : r < 1) : ∃ a : Rates, a.r = r := by
  let z : ℝ := 1/(6*2^166)
  have p : 0 < z := by unfold z; positivity
  have a : z ≤ r := le_trans (by norm_num [z] : z ≤ 1/2) h
  have b := lt_of_le_of_lt a l
  have q := lt_of_lt_of_le p a
  have nz := log_neg p b
  have nr := log_neg q l
  have np := log_neg price_pos price_lt
  have ni : gain⁻¹ < 1 := inv_lt_one_of_one_lt₀ gain_gt
  have ng := log_neg (inv_pos.mpr gain_pos) ni
  have low : log r/log z ≤ 1 := (div_le_iff_of_neg nz).mpr
    (by rw [one_mul]; exact log_le_log p a)
  have bal : gain * price ^ (log gain⁻¹ / log price) = 1 := by
    rw [logarithm price_pos price_lt (inv_pos.mpr gain_pos),mul_inv_cancel₀ gain_pos.ne']
  exact ⟨⟨r,h,l,z,⟨p.le,by norm_num [z]⟩,_,div_pos_of_neg_of_neg nr nz,low,
    logarithm p b q,_,div_pos_of_neg_of_neg ng np,bal,_,
    div_pos_of_neg_of_neg nr np,logarithm price_pos price_lt q⟩,rfl⟩

variable (a : Rates)

theorem Rates.pos : 0 < a.r := lt_of_lt_of_le (by norm_num) a.half

def Rates.factor := 1+a.μ*a.c

theorem Rates.gt : 1 < a.factor := by
  have := a.μpos
  have := a.cpos
  unfold Rates.factor
  exact lt_add_of_pos_right _ (by positivity)

end
end ConjectureLab.Collatz.Route
