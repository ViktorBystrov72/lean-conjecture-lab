module

public import ConjectureLab.CollatzFusionLifts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Consecutive mergers within any prescribed binary class

Start with the desired residue and extend one point at a time.
Every extension preserves the two equal labels at the old points.
An explicit horizon bounds the number of bits to be prescribed.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Fusion
open Finset

noncomputable section

open Partners Savings

variable {r c t s X D m i k : ℕ}

/-- The interval includes X and X+D. -/
def Run (t X D : ℕ) := ∀ i ≤ D, Meet t X (X+i)

theorem Run.next (p : Run t X D) (l : t ≤ s) : Run s X D := by
  intro i h
  simpa only [Nat.add_sub_of_le l] using (p i h).advance (s-t)

theorem Run.shift (p : Run t X D) (m : ℕ) : Run t (2^t*m+X) D := by
  intro i h
  rw [add_assoc]
  exact (lift_meet m).mpr (p i h)

theorem Run.congr (p : Run t X D) (e : m ≡ X [MOD 2^t]) : Run t m D := by
  rcases le_total X m with l | l
  · obtain ⟨z,h⟩ := (Nat.modEq_iff_dvd' l).mp e.symm
    rw [show m=2^t*z+X by omega]
    exact p.shift z
  · obtain ⟨z,h⟩ := (Nat.modEq_iff_dvd' l).mp e
    rw [show X=2^t*z+m by omega] at p
    intro i hi
    have q := p i hi
    rw [add_assoc,lift_meet] at q
    exact q

theorem Run.add (p : Run t X D) (l : X < 2^t) (u : D+1 < 2^t) :
    ∃ Y < 2^(11*t+6), Y ≡ X [MOD 2^t] ∧ Run (11*t+6) Y (D+1) := by
  obtain ⟨z,h,f⟩ := pair (r := t) (show X < 2^t*2 by omega)
    (show X+(D+1) < 2^t*2 by omega)
  refine ⟨2^t*z+X,?_,Nat.mul_add_mod _ _ _,?_⟩
  · rw [show 11*t+6=t+(10*t+6) by omega,pow_add]
    have b := Nat.mul_le_mul_left (2^t) (show z+1 ≤ 2^(10*t+6) from h)
    rw [mul_add,mul_one] at b
    omega
  intro i hi
  rcases eq_or_lt_of_le hi with rfl | e
  · rw [add_assoc]
    exact f
  · exact ((p.shift z).next (by omega : t ≤ 11*t+6)) i (by omega)

def horizon (r : ℕ) : ℕ → ℕ
  | 0 => r
  | D+1 => 11*horizon r D+6

theorem base_le (r D : ℕ) : r ≤ horizon r D := by
  induction D with
  | zero => exact le_rfl
  | succ d ih => rw [horizon]; omega

theorem horizon_formula (r D : ℕ) : 5*horizon r D+3 = (5*r+3)*11^D := by
  induction D with
  | zero => simp [horizon]
  | succ d ih =>
    rw [horizon,pow_succ,← mul_assoc,← ih]
    ring

/-- The initial class can be freely chosen, including a residue
where the interval crosses the boundary of a binary block. -/
theorem runs (hc : c < 2^r) (l : D < 2^r) :
    ∃ X < 2^horizon r D, X%2^r=c ∧ Run (horizon r D) X D := by
  induction D with
  | zero =>
    refine ⟨_,hc,Nat.mod_eq_of_lt hc,fun i hi => ?_⟩
    rw [show i=0 by omega,add_zero]
    exact ⟨rfl,rfl⟩
  | succ d ih =>
    obtain ⟨X,b,e,p⟩ := ih (by omega)
    have lo := base_le r d
    obtain ⟨Y,h,f,q⟩ := p.add b (l.trans_le (Nat.pow_le_pow_right (by decide) lo))
    exact ⟨_,h,Eq.trans (Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 lo) f) e,q⟩

theorem Run.image (p : Run t X D) (hi : i ≤ D) :
    orbit grow (oddSteps t X) X = orbit grow (oddSteps t X) (X+i) := by
  obtain ⟨a,b⟩ := p i hi
  rw [restore,b,restore,a]

theorem Run.same (p : Run t X D) (hi : i ≤ D) : Same X (X+i) :=
  ⟨_,p.image hi⟩

end
end Fusion
end ConjectureLab.Collatz
