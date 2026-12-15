module

public import ConjectureLab.CollatzRouteChannels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absorbing polylogarithmic factors into a prescribed power saving
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Partners Positions Fusion

variable {d r s z u X L D B T : ℕ}

open Filter

theorem log_power (A J : ℕ) : ∀ᶠ s : ℕ in atTop, A*readout s^J ≤ s := by
  have u := (tendsto_pow_const_div_const_pow_of_one_lt J
    (by norm_num : (1:ℝ) < 2)).const_mul (16*(A:ℝ))
  rw [mul_zero] at u
  obtain ⟨N,h⟩ := eventually_atTop.1
    (u.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))
  filter_upwards [eventually_ge_atTop (2^N)] with s hs
  have p : s ≠ 0 := (lt_of_lt_of_le (Nat.two_pow_pos _) hs).ne'
  have m := h (readout s) (by unfold readout; have := (Nat.le_log2 p).mpr hs; omega)
  change 16*(A:ℝ)*((readout s:ℝ)^J / 2^readout s) < 1 at m
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at m
  have r : 16*A*readout s^J < 2^readout s := by exact_mod_cast m
  rw [readout,pow_add,show (2:ℕ)^4=16 by rfl,mul_assoc] at r
  unfold readout
  have := Nat.log2_self_le p
  omega

theorem polylog (A J r : ℕ) :
    ∀ᶠ s : ℕ in atTop, (A*readout s^J)^r ≤ s := by
  filter_upwards [log_power (A^r) (J*r)] with s h
  rwa [mul_pow,← pow_mul]

theorem absorb {q : ℕ} (p : 0 < q) (a : 0 < n)
    (g : s^(2*q) ≤ n^(2*q+1)) (h : u^(4*q) ≤ s) :
    (u*s)^q ≤ n^(q+1) := by
  have e : s ≤ n^2 := by
    apply (Nat.pow_le_pow_iff_left (show 2*q ≠ 0 by omega)).mp
    rw [← pow_mul]
    exact g.trans (Nat.pow_le_pow_right a (by omega))
  have f : u^(2*q) ≤ n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul,show 2*q*2=4*q by omega]
    exact h.trans e
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_comm q 2,mul_pow,show (q+1)*2=1+(2*q+1) by omega,
    pow_add n 1,pow_one]
  exact Nat.mul_le_mul f g

end
end ConjectureLab.Collatz.Route
