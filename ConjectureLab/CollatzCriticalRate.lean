module

public import ConjectureLab.CollatzRateCriterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import ConjectureLab.CollatzPreimageRate

/-!
# A common critical base for the error

One real number describes the worst error over all starts and over
each complete interval of doublings of any single start.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Frontier
open Finset

noncomputable section

open Partners

variable {d t n : ℕ} {q ρ : ℝ}

theorem Rate.mono (r : Rate ρ) (p : 0 ≤ ρ) (le : ρ ≤ q) : Rate q := by
  obtain ⟨C,cp,h⟩ := r
  exact ⟨C,cp,fun m n pn => (h m n pn).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p le m) cp.le)⟩

theorem rate_upper (hr : 3 < ρ) (a : (2:ℝ)^419 ≤ ρ^210) : Rate ρ := by
  have r : 0 < ρ := by linarith
  obtain ⟨K,h⟩ := Routing.preimage_rate
  refine ⟨K+1,by positivity,fun d n pn => ?_⟩
  have le : (2:ℝ)^Routing.clock d ≤ ρ^d := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 210 ≠ 0)).mp
    rw [← pow_mul,← pow_mul,mul_comm d,pow_mul ρ]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) a d)
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by unfold Routing.clock; omega)
  have cap : defect d n ≤ K*2^Routing.clock d := by
    have := h n pn d
    unfold defect
    omega
  have real : (defect d n:ℝ) ≤ K* (2:ℝ)^Routing.clock d := by exact_mod_cast cap
  exact real.trans (mul_le_mul (by linarith) le (by positivity) (by positivity))

def candidates := {r : ℝ | 3 < r ∧ Rate r}
def critical : ℝ := sInf candidates

private theorem admitted : (4:ℝ) ∈ candidates := by
  refine ⟨by norm_num,rate_upper (by norm_num) ?_⟩
  rw [show (4:ℝ)=2^2 by norm_num,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by decide)

theorem critical_ge : 3 ≤ critical :=
  le_csInf ⟨_,admitted⟩ (fun _ a => a.1.le)

theorem critical_le (hr : 3 < ρ) (r : Rate ρ) : critical ≤ ρ :=
  csInf_le (show BddBelow candidates from ⟨3,fun _ a => a.1.le⟩) ⟨hr,r⟩

theorem critical_lt_iff : critical < q ↔ Beats q := by
  constructor
  · intro l
    by_contra h
    exact l.not_ge (le_csInf ⟨_,admitted⟩ fun r a => le_of_not_gt fun lt =>
      h ⟨r,a.1,lt,a.2⟩)
  · rintro ⟨r,p,l,h⟩
    exact (critical_le p h).trans_lt l

/-- Every strictly larger base gives a uniform bound at all starts. -/
theorem above (h : critical < q) : Rate q := by
  obtain ⟨r,p,l,a⟩ := critical_lt_iff.mp h
  exact a.mono (by linarith) l.le

set_option exponentiation.threshold 500 in
/-- The explicit inverse clock gives a strict improvement on base 4. -/
theorem upper_power : critical^210 ≤ (2:ℝ)^419 := by
  by_contra! high
  have p : 0 < critical := lt_of_lt_of_le (by norm_num) critical_ge
  obtain ⟨r,hr,a,b⟩ := exists_pow_btwn (by decide : 210 ≠ 0) high (by positivity)
  have low : (3:ℝ)^210 < 2^419 := by exact_mod_cast (by decide : 3^210 < 2^419)
  have t := (pow_lt_pow_iff_left₀ (by norm_num) hr.le (by decide : 210 ≠ 0)).mp (low.trans a)
  have l := critical_le t (rate_upper t a.le)
  exact b.not_ge (pow_le_pow_left₀ p.le l _)


theorem below (pn : 0 < n) (b : ℕ) (hd : 0 < d) (hq : 3 < q)
    (le : q ≤ critical) :
    ∃ i < width (d+1), q^d ≤ 2*(defect (d+1) (2^(b+i)*n):ℝ) := by
  have z := le_self_pow₀ (show 1 ≤ q by linarith) hd.ne'
  have existsPrice : ∃ t : ℕ, (2:ℝ)^t < q^d ∧ q^d ≤ 2*2^t := by
    obtain ⟨j,lo,hi⟩ := exists_nat_pow_near (show 1 ≤ q^d by linarith)
      (by norm_num : (1:ℝ)<2)
    rcases lo.eq_or_lt with e | l
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by
        rintro rfl; rw [pow_zero] at e; linarith)
      rw [pow_succ] at e
      exact ⟨t,by linarith,by linarith⟩
    · rw [pow_succ] at hi
      exact ⟨j,l,by linarith⟩
  obtain ⟨j,cost,hi⟩ := existsPrice
  by_contra! all
  refine le.not_gt (critical_lt_iff.mpr ((beats_iff_block pn hq b).mpr ⟨d,j,hd,cost,?_⟩))
  intro i w
  have a := all i w
  have b' : (defect (d+1) (2^(b+i)*n):ℝ) < (2:ℝ)^j := by
    linarith only [a,hi]
  exact_mod_cast b'

end
end Frontier
end ConjectureLab.Collatz
