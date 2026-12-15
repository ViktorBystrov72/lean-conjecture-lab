module

public import ConjectureLab.CollatzRouteInterpolate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise estimates for an intermediate and a terminal slice
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Real

variable (a : Rates) {ρ θ S g f : ℝ}

theorem commute_power {u : ℝ} (hu : 0 ≤ u) (d : ℕ) (α : ℝ) :
    (u^d)^α = (u^α)^d := by
  rw [← rpow_natCast_mul hu, mul_comm, rpow_mul_natCast hu]

theorem Rates.cancel (d k : ℕ) (ρ : ℝ) :
    (gain^d * a.z^k)^(ρ*a.μ) * (price^d)^((ρ*a.μ)*a.c) = (a.r^k)^ρ := by
  have hg := gain_pos
  have hp := price_pos
  have hz := a.tiny.1
  rw [mul_comm (ρ*a.μ) a.c,rpow_mul (by positivity : 0 ≤ price^d),commute_power hp.le d a.c,
    ← mul_rpow (by positivity) (by positivity),mul_right_comm (gain^d),← mul_pow,a.balance,
    one_pow,one_mul,mul_comm ρ,rpow_mul (by positivity),commute_power hz k a.μ,a.exponent]

theorem Rates.intermediate (d k : ℕ) (ps : 0 ≤ S) (ls : S ≤ 1)
    (pg : 0 ≤ g) (lf : f ≤ g^θ) (lt : θ ≤ 1) (l : ρ ≤ 1) :
    S*a.r^k*f ≤ (gain^d*a.z^k)^(ρ*a.μ) * (price^d)^((ρ*a.μ)*a.c) * (S*g)^θ := by
  have hr := a.pos
  rw [a.cancel,mul_rpow ps pg,mul_comm S]
  have u := self_le_rpow_of_le_one ps ls lt
  have v := self_le_rpow_of_le_one (by positivity : 0 ≤ a.r^k)
    (pow_le_one₀ hr.le a.lt.le) l
  exact (mul_le_mul_of_nonneg_left lf (by positivity)).trans
    (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul v u ps (by positivity)) (by positivity))

theorem Rates.terminal (d k L : ℕ) (p : 0 ≤ ρ) (q : ρ*L ≤ a.κ) (u : d ≤ L*k) :
    a.r^k ≤ (price^d)^ρ := by
  have h : (d:ℝ)*ρ ≤ a.κ*k := by
    calc
      _ ≤ ((L:ℝ)*k)*ρ := mul_le_mul_of_nonneg_right (by exact_mod_cast u) p
      _ = ρ*L*k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right q (by positivity)
  rw [← a.last,← rpow_mul_natCast price_pos.le,← rpow_natCast_mul price_pos.le]
  exact rpow_le_rpow_of_exponent_ge price_pos price_lt.le h

theorem Rates.final_bound (d k L : ℕ) (p : 0 ≤ ρ) (e : ρ + θ = 1)
    (t : 0 ≤ θ) (q : ρ*L ≤ a.κ) (u : d ≤ L*k)
    (ps : 0 ≤ S) (ls : S ≤ 1) (pg : 0 ≤ g) (lf : f ≤ g^θ) :
    S*a.r^k*f ≤ ρ*price^d + θ*(S*g) := by
  have := price_pos
  have := a.pos
  apply le_trans _ (geom_mean_le_arith_mean2_weighted p t (by positivity) (by positivity) e)
  rw [mul_rpow ps pg,← mul_assoc _ (S^θ),mul_comm S (a.r^k)]
  exact (mul_le_mul_of_nonneg_left lf (by positivity)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul (a.terminal d k L p q u)
      (self_le_rpow_of_le_one ps ls (by linarith)) ps (by positivity)) (by positivity))

end
end ConjectureLab.Collatz.Route
