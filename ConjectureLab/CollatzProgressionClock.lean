module

public import ConjectureLab.CollatzProgressionBounds
public import ConjectureLab.CollatzRateEndpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The unrestricted inverse clock plus a fixed overhead

At every sufficiently large odd count the same exact time works
for all starting classes and all targets prime to three. The extra
time over the worst unrestricted inverse time depends only on
the modulus, even when the prescribed odd count increases.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Progressions
open Finset

noncomputable section

open Positions Frontier Partners Savings

variable {M d j t s h k x b y : ℕ}

theorem Routes.join (q : Routes M j s) (h : Supply d t) :
    Routes M (j+d) (s+t) := by
  intro v u b
  obtain ⟨x,a,p⟩ := h v u
  obtain ⟨y,g,e⟩ := q x a b
  exact ⟨_,g.join p,e⟩

theorem Routes.later (q : Routes M d t) (h : t ≤ s) :
    Routes M d s := by
  simpa only [Nat.add_zero,Nat.add_sub_of_le h] using
    q.extra (j := 0) (s := s-t) (by omega)

theorem Routes.splice (q : Routes M j s) (p : 0<j) (l : j ≤ d) :
    Routes M d (s+(worst d-j)) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le l
  exact q.join (trim (worst_covers _) p)

theorem clock (pm : 0<M) (dep : depth M ≤ d) (time : allowance M+worst d ≤ t) :
    Routes M d t := by
  obtain ⟨j,s,p,l,r,q⟩ := schedule pm
  exact (q.splice p (l.trans dep)).later (by omega)

theorem Routes.bound (q : Routes M d t) : worst d ≤ t :=
  worst_le.mpr (fun v u => by obtain ⟨y,f,_⟩ := q v u 0; exact ⟨_,f⟩)

/-- Every fixed positive modulus has the same critical exponent
as the unrestricted problem, including the question at the endpoint. -/
def ResidueRate (M : ℕ) (ρ : ℝ) : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ d ≥ depth M, ∃ t : ℕ, (2:ℝ)^t ≤ C*ρ^d ∧ Routes M d t

theorem residue_rate {ρ : ℝ} (pm : 0<M) (hr : 1 ≤ ρ) :
    ResidueRate M ρ ↔ ClockRate ρ := by
  constructor
  · rintro ⟨C,p,g⟩
    let A := (2:ℝ)^(4*depth M)
    refine ⟨max C A,lt_of_lt_of_le p (le_max_left _ _),fun d => ?_⟩
    have r : 1 ≤ ρ^d := one_le_pow₀ hr
    by_cases l : depth M ≤ d
    · obtain ⟨t,le,f⟩ := g d l
      exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) f.bound).trans
        (le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)))
    have lo : (2:ℝ)^worst d ≤ A := by
      unfold A
      exact pow_le_pow_right₀ (by norm_num) (by have := (worst_bounds d).2; omega)
    exact (lo.trans (le_max_right _ _)).trans
      (le_mul_of_one_le_right (le_trans p.le (le_max_left _ _)) r)
  · rintro ⟨C,p,f⟩
    refine ⟨(2:ℝ)^allowance M*C,by positivity,fun d l =>
      ⟨_,?_,clock pm l le_rfl⟩⟩
    rw [pow_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left (f _) (by positivity)

theorem residue_endpoint (pm : 0<M) : ResidueRate M critical ↔ Rate critical := by
  exact (residue_rate pm (show 1 ≤ critical by linarith [critical_gt_three])).trans
    endpoint_iff.symm

end
end Progressions
end ConjectureLab.Collatz
