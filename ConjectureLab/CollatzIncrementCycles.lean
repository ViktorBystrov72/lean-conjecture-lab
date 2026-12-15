module

public import ConjectureLab.CollatzIncrementParents
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A gap separating periodic targets from all other positive targets
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open InverseMass Periods

def residual (z : ℕ) : ℝ := z - ceiling z

theorem residual_nonneg (u : ¬3 ∣ z) : 0 ≤ residual z :=
  sub_nonneg.mpr (ceiling_bounds u).2

theorem residual_path (u : ¬3 ∣ y) (p : Path t d y z) :
    residual z ≤ gain t d * residual y := by
  have a := propagate u p
  rw [score_gain] at a
  unfold residual
  linarith only [a]

theorem on_cycle (u : ¬3 ∣ z) (h : z ∈ periodicPoints) : ceiling z = z := by
  obtain ⟨_,_,c⟩ := has_circuit h
  apply le_antisymm (ceiling_bounds u).2
  by_contra! b
  have p : 0 < residual z := sub_pos.mpr b
  exact (residual_path u c.path).not_gt (mul_lt_of_lt_one_left p (c.below u))

theorem finite_gap (l : 0 < d) (u : ¬3 ∣ z) (h : z ∉ periodicPoints) :
    (z:ℝ)^2 < 3 * (z - correction d z)^2 := by
  obtain ⟨x,p⟩ := opt_at l u
  have a : 0 < x := by have := p.odd; omega
  have b : ∀ i < time d z, orbit shortcut i x ∉ periodicPoints := by
    intro i m v
    apply h
    rw [← p.path.1]
    exact along v m.le
  have e := transient_square a b
  rw [p.path.1,p.path.2] at e
  have f : ((2:ℝ)^(time d z)*z)^2 < 3*((x:ℝ)*3^d)^2 := by exact_mod_cast e
  rw [correction_eq p,score,sub_sub_cancel]
  field_simp
  linarith only [f]

theorem gap (u : ¬3 ∣ z) (h : z ∉ periodicPoints) :
    (z:ℝ)^2 ≤ 3 * (residual z)^2 := by
  have a := (((correction_limit u).const_sub (z:ℝ)).pow 2).const_mul 3
  exact ge_of_tendsto a ((eventually_gt_atTop 0).mono fun _ l => (finite_gap l u h).le)

theorem below_three_sevenths (u : ¬3 ∣ z) {c : ℝ} (b : c ≤ z)
    (e : (z:ℝ)^2 ≤ 3 * (z-c)^2) : c < 3*z/7 := by
  have p : 0 < (z:ℝ) := by exact_mod_cast (by omega : 0 < z)
  by_contra! a
  have f := pow_le_pow_left₀ (sub_nonneg.mpr b) (show (z:ℝ)-c ≤ 4*z/7 by linarith) 2
  nlinarith only [sq_pos_of_pos p,f,e]

theorem cycle_test (u : ¬3 ∣ z) :
    z ∈ periodicPoints ↔ ∃ d, 3*(z:ℝ)/7 < correction d z := by
  constructor
  · intro a
    have p : 0 < (z:ℝ) := by exact_mod_cast (by omega : 0 < z)
    exact ((correction_limit u).eventually (lt_mem_nhds
      (show 3*(z:ℝ)/7 < ceiling z by rw [on_cycle u a]; linarith))).exists
  rintro ⟨d,e⟩
  by_contra h
  rcases Nat.eq_zero_or_pos d with rfl|l
  · simp [correction] at e
    have := Nat.cast_nonneg (α:=ℝ) z
    linarith
  exact e.not_ge (below_three_sevenths u (correction_bounds l u).2.le (finite_gap l u h).le).le

theorem cycle_iff (u : ¬3 ∣ z) : z ∈ periodicPoints ↔ ceiling z = z := by
  refine ⟨on_cycle u,fun e => ?_⟩
  by_contra h
  have m := below_three_sevenths u (ceiling_bounds u).2 (gap u h)
  rw [e] at m
  linarith only [m,Nat.cast_nonneg (α:=ℝ) z]

end
end ConjectureLab.Collatz.Increments
