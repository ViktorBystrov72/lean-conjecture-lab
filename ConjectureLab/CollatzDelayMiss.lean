module

public import ConjectureLab.CollatzDelayCrossing
public import ConjectureLab.CollatzTallyFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Failure forces sustained linear growth of the observed imbalance
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Delays

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Fusion Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

/-- Never crossing and never hitting one are the same condition. -/
theorem cross_iff (p : 0 < x) :
    ReachesOne step x ↔ ∃ s, Cross s x := by
  constructor
  · intro h
    obtain ⟨t,d,c⟩ := exists_clock p h
    exact ⟨_,c.necessary⟩
  rintro ⟨s,a⟩
  obtain ⟨i,_,u⟩ := a.low
  exact reachesOne_of_shortcut_meeting (k:=i) (l:=0) rfl
    (Tally.small_reaches (shortcut_positive p _) u)

theorem miss_counts (p : 0 < x) (g : ¬ ReachesOne step x)
    (l : x ≤ 2^k) (s : ℕ) :
    147*(s+13) ≤ 233*oddSteps s x+147*k := by
  have b : ¬ Cross s x := fun r => g ((cross_iff p).mpr ⟨s,r⟩)
  unfold Cross at b
  have a := (le_of_not_gt b).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l 147))
  rw [← pow_mul,mul_comm k,← pow_add] at a
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp a

theorem miss_skew (p : 0 < x) (g : ¬ ReachesOne step x)
    (l : x ≤ 2^k) (s : ℕ) :
    61*(s:ℝ)+3822 ≤ 233*observed s x+294*k := by
  have m : (147:ℝ)*(s+13) ≤ 233*oddSteps s x+147*k := by
    exact_mod_cast miss_counts p g l s
  unfold observed skew
  linarith only [m]

theorem miss_limit (p : 0 < x) (g : ¬ ReachesOne step x) :
    Tendsto (fun s => observed s x) atTop atTop := by
  refine tendsto_atTop.2 (fun a => ?_)
  obtain ⟨m,h⟩ := exists_nat_gt (233*a+294*x)
  filter_upwards [eventually_ge_atTop m] with s l
  have u : (m:ℝ) ≤ s := by exact_mod_cast l
  linarith only [h,u,miss_skew p g (Nat.lt_two_pow_self (n:=x)).le s,
    Nat.cast_nonneg (α:=ℝ) s]

theorem limit_iff (p : 0 < x) :
    Tendsto (fun s => observed s x) atTop atTop ↔ ¬ ReachesOne step x := by
  refine ⟨fun f g => ?_,miss_limit p⟩
  obtain ⟨t,d,c⟩ := exists_clock p g
  obtain ⟨j,q,u⟩ := ((eventually_ge_atTop t).and
    (f.eventually (eventually_gt_atTop (skew t d+1)))).exists
  rcases c.skew_late q with e|e <;> linarith only [e,u]

end
end Delays
end ConjectureLab.Collatz
