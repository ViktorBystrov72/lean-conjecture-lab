module

public import ConjectureLab.CollatzCoverRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A finite criterion for a uniform error exponent

For q greater than three, beating the exponential base q at all starts
is equivalent to one finite test along the doublings of a single
positive start. The extra odd input in the test provides a unit when
the time block is repeated.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Frontier
open Finset

noncomputable section

open Partners

variable {n d t : ℕ} {q ρ C : ℝ}

def Beats (q : ℝ) : Prop := ∃ ρ : ℝ, 3 < ρ ∧ ρ < q ∧ Rate ρ

theorem Supply.beats (supply : Supply d t) (hd : 0 < d)
    (hq : 3 < q) (price : (2:ℝ)^t < q^d) : Beats q := by
  have h : max ((3:ℝ)^d) (2^t) < q^d :=
    max_lt (pow_lt_pow_left₀ hq (by norm_num) hd.ne') price
  have qp : 0 < q := by linarith
  obtain ⟨r,rp,a,b⟩ := exists_pow_btwn hd.ne' h (by positivity)
  have lt : 3 < r := (pow_lt_pow_iff_left₀ (by norm_num) rp.le hd.ne').mp
    ((le_max_left _ _).trans_lt a)
  exact ⟨r,lt,(pow_lt_pow_iff_left₀ rp.le qp.le hd.ne').mp b,
    supply.rate hd lt ((le_max_right _ _).trans a.le)⟩

/-- A dyadic threshold fitting between a smaller exponential upper
bound and the proposed base at the preceding depth. -/
theorem threshold_exists (hr : 3 < ρ) (lt : ρ < q) (C : ℝ) :
    ∃ d t : ℕ, 0 < d ∧ C*ρ^(d+1) < 2^t ∧ (2:ℝ)^t < q^d := by
  have r : 0 < ρ := by linarith
  let M := max 1 C
  have mp : 1 ≤ M := le_max_left _ _
  have gt : 1 < q/ρ := (one_lt_div r).mpr lt
  obtain ⟨d,h⟩ := pow_unbounded_of_one_lt (2*M*ρ) gt
  have hd : 0 < d := by
    by_contra! le
    rw [show d=0 by omega,pow_zero] at h
    linarith only [h,hr,mul_le_mul_of_nonneg_right mp r.le]
  rw [div_pow,lt_div_iff₀ (by positivity)] at h
  have a : 1 ≤ M*ρ^(d+1) :=
    one_le_mul_of_one_le_of_one_le mp (one_le_pow₀ (by linarith))
  obtain ⟨k,low,high⟩ := exists_nat_pow_near a (by norm_num : (1:ℝ) < 2)
  refine ⟨d,k+1,hd,(mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans_lt high,?_⟩
  rw [pow_succ 2]
  rw [pow_succ] at low
  linarith only [low,h]

/-- The supplied starting value may even be one. The interval may
start at any preassigned exponent. -/
theorem beats_iff_block (pn : 0 < n) (hq : 3 < q) (b : ℕ) :
    Beats q ↔ ∃ d t : ℕ, 0 < d ∧ (2:ℝ)^t < q^d ∧ Block n b (d+1) t := by
  constructor
  · rintro ⟨r,hr,lt,C,_,h⟩
    obtain ⟨d,t,hd,a,c⟩ := threshold_exists hr lt C
    refine ⟨d,t,hd,c,fun i _ => ?_⟩
    exact_mod_cast (h (d+1) _ (Nat.mul_pos (Nat.two_pow_pos (b+i)) pn)).trans_lt a
  · rintro ⟨d,t,hd,c,h⟩
    exact (h.tight pn (Nat.succ_pos d)).supply.beats hd hq c

theorem beats_iff_supply (hq : 3 < q) :
    Beats q ↔ ∃ d t : ℕ, 0 < d ∧ (2:ℝ)^t < q^d ∧ Supply d t := by
  constructor
  · intro h
    obtain ⟨d,t,hd,c,s⟩ := (beats_iff_block (by decide : 0 < 1) hq 0).mp h
    exact ⟨d,t,hd,c,(s.tight (by decide) (Nat.succ_pos d)).supply⟩
  · rintro ⟨d,t,hd,c,h⟩
    exact h.beats hd hq c

end
end Frontier
end ConjectureLab.Collatz
