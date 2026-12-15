module

public import ConjectureLab.CollatzLinearRouteWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A fixed number of doublings suffices for interpolation
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearRoute

open Finset Route Real
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t l d r : ℕ} {a : Bool} {w v u : List Bool}
variable {e f : List ℤ} {z : ℝ}
structure Shares (a : Rates) (ρ β γ : ℝ) : Prop where
  left : 0 ≤ ρ
  middle : 0 ≤ β
  right : 0 ≤ γ
  sum : ρ+β+γ=1
  ratio : a.c*β=ρ
  saving : 2*β ≤ a.μ

variable {A : Rates} {ρ β γ : ℝ}

theorem shares (A : Rates) : ∃ j : ℕ, ∃ β γ : ℝ, Shares A (A.factor^j)⁻¹ β γ := by
  let t := min (1/2) (A.μ*A.c/2)
  have := A.cpos
  have := A.μpos
  have q : 0 < t := by unfold t; positivity
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt t⁻¹ A.gt
  have := lt_trans zero_lt_one A.gt
  let ρ := (A.factor^j)⁻¹
  have r : ρ ≤ t := (inv_le_comm₀ (by positivity) q).mpr hj.le
  obtain ⟨l,u⟩ := le_min_iff.mp r
  have p : 0 < ρ := by unfold ρ; positivity
  have d : ρ/A.c ≤ A.μ/2 := (div_le_iff₀ A.cpos).mpr (by linarith)
  refine ⟨j,ρ/A.c,1-ρ-ρ/A.c,p.le,by positivity,?_,by unfold ρ; ring,?_,by linarith⟩
  · linarith only [l,u,d,A.μle]
  exact mul_div_cancel₀ _ A.cpos.ne'

theorem Shares.discount_le (s : Shares A ρ β γ) : A.r ≤ discount^β := by
  have t : A.z ≤ 1/2^100 := by linarith only [A.tiny.2]
  rw [← A.exponent]
  calc
    _ ≤ (1/2^100:ℝ)^A.μ := rpow_le_rpow A.tiny.1 t A.μpos.le
    _ ≤ (1/2^100:ℝ)^(2*β) := rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) s.saving
    _ = _ := by rw [rpow_mul (by positivity),rpow_two]; norm_num [discount]

theorem Shares.cancel (s : Shares A ρ β γ) (d k : ℕ) :
    A.r^k ≤ (price^d)^ρ * (gain^d*discount^k)^β := by
  have := price_pos
  have := gain_pos
  have := constants.1
  rw [← s.ratio,rpow_mul (by positivity),commute_power price_pos.le d A.c,
    ← mul_rpow (by positivity) (by positivity),← mul_assoc,← mul_pow,mul_comm _ gain,
    A.balance,one_pow,one_mul,commute_power constants.1.le]
  exact pow_le_pow_left₀ A.pos.le s.discount_le _

end
end ConjectureLab.Collatz.LinearRoute
