module

public import ConjectureLab.CollatzDelayForecast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Two conditional rounding rules and a lower bound for the forecast error
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Delays

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Fusion Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

theorem Clock.ceil_iff (c : Clock x t d) :
    ⌈(log x+d*log 6)/log 2⌉ = (↑(t+d:ℕ) : ℤ) ↔ residue x t d < 2 := by
  have r := log_nonneg c.lower
  have p : 0 < residue x t d := by linarith only [c.lower]
  have l := c.odd_time
  rw [Int.ceil_eq_iff,← log_lt_log_iff p (by norm_num)]
  push_cast
  rw [lt_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2)),
    div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))]
  constructor
  · rintro ⟨u,_⟩
    linarith only [l,u]
  intro h
  constructor <;> linarith only [h,l,r]

theorem Clock.depth_iff (c : Clock x t d) :
    ⌈(log x+skew t d*log 2)/log (4/3)⌉ = (d:ℤ) ↔ residue x t d < 4/3 := by
  have r := log_nonneg c.lower
  have p : 0 < residue x t d := by linarith only [c.lower]
  have l := c.skew_time
  rw [Int.ceil_eq_iff,← log_lt_log_iff p (by norm_num)]
  push_cast
  rw [lt_div_iff₀ base_pos,div_le_iff₀ base_pos]
  constructor
  · rintro ⟨u,_⟩
    linarith only [l,u]
  intro h
  constructor <;> linarith only [h,l,r]

theorem Cell.drift (f : Cell k s x) (g : Cell k s y) (p : 0 < s) :
    forecast s y < forecast s x + 8 := by
  have z : 0 < x := (Nat.two_pow_pos _).trans_le f.low
  have w : 0 < y := (Nat.two_pow_pos _).trans_le g.low
  have m : (y:ℝ) < 2*x := by
    have h := g.high
    rw [pow_succ] at h
    exact_mod_cast (show y < 2*x by have := f.low; omega)
  have a := log_lt_log (by positivity) m
  rw [log_mul (by norm_num) (by positivity)] at a
  apply lt_of_mul_lt_mul_right _ base_pos.le
  rw [add_mul,forecast_mul,forecast_mul,observed,observed,g.count p le_rfl,
    f.count p le_rfl]
  have d := log_lt_log (by norm_num) (by norm_num : (2:ℝ)^3 < (4/3)^8)
  rw [log_pow,log_pow] at d
  push_cast at d
  linarith only [a,d]

theorem forecast_limit :
    ∃ K : ℕ, ∀ k s m : ℕ, 0 < s → s+K+m ≤ k →
      ∃ x D : ℕ, Cell k s x ∧ Arrival x D ∧
        14385*(m:ℝ) ≤ 4567*(|forecast s x-D|+4) := by
  obtain ⟨K,u⟩ := spread
  refine ⟨K,fun k s m p l => ?_⟩
  obtain ⟨x,y,D,f,g,a,b,h⟩ := u k s m p l
  have e : (28770:ℝ)*m+4567*↑(k+6:ℕ) ≤ 4567*D := by
    rw [add_comm]
    exact_mod_cast h
  rcases error_pair (forecast s) e (f.drift g p).le with r|r
  · exact ⟨x,k+6,f,a,by linarith only [r]⟩
  exact ⟨y,D,g,b,by linarith only [r]⟩

end
end Delays
end ConjectureLab.Collatz
