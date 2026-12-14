module

public import ConjectureLab.CollatzCriticalRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A lower bound for the critical base

An elementary weighted count gives a family of algebraic lower
bounds. In particular, any proposed uniform base below 2^(110/67)
fails, even on repeated doublings of one.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Frontier
open Finset

noncomputable section

open Partners

variable {a b j : ℕ} {ρ : ℝ}

private theorem compare (p : 0 < b) (lt : b < a) (hj : 0 < j)
    (ok : Block 1 0 (b*j) (a*j)) :
    2*((3*b)^b*(a-b)^(a-b))^j ≤ 3*(a^a)^j := by
  have d := Nat.mul_pos p hj
  have e : small (b*j) (a*j) 0 1 = range (width (b*j)) :=
    filter_eq_self.mpr fun i hi => ok i (mem_range.mp hi)
  have count := small_count (by decide : 0 < 1) d (a*j) 0
  rw [e,card_range] at count
  have w := width_eq d
  have h := tilt_bound (a*j) (b*j) b (a-b)
  rw [Nat.add_sub_of_le lt.le,← Nat.sub_mul] at h
  have c := (Nat.mul_le_mul_right ((a-b)^((a-b)*j))
    (Nat.mul_le_mul_right (b^(b*j)) count)).trans h
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_pow]
  rw [← mul_assoc,← mul_assoc,← w]
  linarith only [Nat.mul_le_mul_left 3 c]

private theorem large_power (hr : 3 < ρ) (h : ρ^b < 2^a)
    (lt : b < a) (count : a^a < (3*b)^b*(a-b)^(a-b)) (C : ℝ) :
    ∃ j : ℕ, 0 < j ∧ C*ρ^(b*j) < 2^(a*j) ∧
      3*(a^a)^j < 2*((3*b)^b*(a-b)^(a-b))^j := by
  let U := a^a
  let V := (3*b)^b*(a-b)^(a-b)
  have r : 0 < ρ := by linarith
  have p : 0 < (U:ℝ) := by exact_mod_cast (show 0 < U from Nat.pow_pos (by omega))
  have v : (U:ℝ) < V := by exact_mod_cast count
  have g : 1 < min ((2:ℝ)^a / ρ^b) ((V:ℝ)/U) :=
    lt_min ((one_lt_div (by positivity)).mpr h) ((one_lt_div p).mpr v)
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (max C 2) g
  have jp : 0 < j := by
    by_contra! le
    rw [show j=0 by omega,pow_zero] at hj
    have := le_max_right C (2:ℝ)
    linarith
  have k : C < ((2:ℝ)^a / ρ^b)^j := ((le_max_left _ _).trans_lt hj).trans_le
    (pow_le_pow_left₀ (by linarith only [g]) (min_le_left _ _) j)
  have l : 2 < ((V:ℝ)/U)^j := ((le_max_right _ _).trans_lt hj).trans_le
    (pow_le_pow_left₀ (by linarith only [g]) (min_le_right _ _) j)
  rw [div_pow,lt_div_iff₀ (by positivity),← pow_mul,← pow_mul] at k
  rw [div_pow,lt_div_iff₀ (by positivity)] at l
  refine ⟨j,jp,k,?_⟩
  have z : 3*(U:ℝ)^j < 2*(V:ℝ)^j := by linarith only [l,pow_pos p j]
  exact_mod_cast z

theorem Rate.lower (r : Rate ρ) (hr : 3 < ρ) (p : 0 < b) (lt : b < a)
    (count : a^a < (3*b)^b*(a-b)^(a-b)) : (2:ℝ)^a ≤ ρ^b := by
  by_contra! h
  obtain ⟨C,_,bound⟩ := r
  obtain ⟨j,hj,low,gt⟩ := large_power hr h lt count C
  apply gt.not_ge
  apply compare p lt hj
  intro i _
  exact_mod_cast (bound (b*j) _ (Nat.mul_pos (Nat.two_pow_pos (0+i))
    (by decide : 0 < 1))).trans_lt low

theorem critical_floor (p : 0 < b) (lt : b < a)
    (count : a^a < (3*b)^b*(a-b)^(a-b)) : (2:ℝ)^a ≤ critical^b := by
  by_contra! high
  obtain ⟨r,hr,m,l⟩ := exists_pow_btwn p.ne' high (by positivity)
  have pos : 0 < critical := lt_of_lt_of_le (by norm_num) critical_ge
  have t := (pow_lt_pow_iff_left₀ pos.le hr.le p.ne').mp m
  exact l.not_ge ((above t).lower (critical_ge.trans_lt t) p lt count)

theorem lower_power : (2:ℝ)^110 ≤ critical^67 :=
  critical_floor (by decide) (by decide) (by decide)

theorem critical_gt_three : 3 < critical := by
  have p : 0 < critical := lt_of_lt_of_le (by norm_num) critical_ge
  apply (pow_lt_pow_iff_left₀ (by norm_num) p.le (by decide : 67 ≠ 0)).mp
  exact lt_of_lt_of_le (by norm_num) lower_power

theorem universal_lower (n b d : ℕ) (pn : 0 < n) (hd : 0 < d) :
    ∃ i < width (d+1), critical^d ≤ 2*(defect (d+1) (2^(b+i)*n):ℝ) :=
  below pn b hd critical_gt_three le_rfl

end
end Frontier
end ConjectureLab.Collatz
