module

public import ConjectureLab.CollatzContactLattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Correction at the smallest source of a high target
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Contacts

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Minima Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

/-- Comparison with all arrivals that use at most B odd steps.
The caller supplies a path from x. -/
def Cheapest (B y x : ℕ) : Prop :=
  ∀ ⦃z s i⦄, Path s i z y → i ≤ B → x ≤ z

theorem cheapest_exists (B y : ℕ) :
    ∃ x t j, Path t j x y ∧ j ≤ B ∧ Cheapest B y x := by
  classical
  have a : ∃ x t j, Path t j x y ∧ j ≤ B := ⟨y,0,0,at_start _,Nat.zero_le _⟩
  obtain ⟨t,j,p,b⟩ := Nat.find_spec a
  exact ⟨Nat.find a,t,j,p,b,fun _ s i q l => Nat.find_min' a ⟨s,i,q,l⟩⟩

theorem Cheapest.stays (h : Cheapest B y x) (p : Path t j x y) (b : j ≤ B) :
    Descent.Stays t x := by
  intro i l
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  have u := p.1
  have v := p.2
  rw [shortcut_orbit_add] at u
  rw [oddSteps_add] at v
  exact h (show Path k (oddSteps k (orbit shortcut i x)) (orbit shortcut i x) y from
    ⟨u,rfl⟩) (by omega)

theorem corrected (p : Path t j x y) (b : j ≤ B) :
    3*(index B t j:ℝ)*y = 3^B*(3*x+Descent.correction t x) := by
  have a := Descent.endpoint t x
  rw [p.1,Peaks.slope,p.2] at a
  rw [mul_assoc,mul_left_comm (3:ℝ),a,← mul_assoc,index_mul b]

theorem high_input (p : Path t j x y) (u : 3^j ≤ y) : 2^(t-1) ≤ x := by
  have a := Descent.endpoint t x
  rw [p.1,Peaks.slope,p.2,gain,div_mul_eq_mul_div,eq_div_iff (by positivity)] at a
  have l : 3*(2:ℝ)^t ≤ 3*x+Descent.correction t x := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<3^j)
    have g := mul_le_mul_of_nonneg_right (show (3:ℝ)^j ≤ y by exact_mod_cast u)
      (by positivity : (0:ℝ) ≤ 3*2^t)
    linarith only [a,g]
  have f : 2*2^t+1 ≤ 3*x := by
    have e : 2*(2:ℝ)^t+1 ≤ 3*x := by linarith only [l,Descent.correction_cap t x]
    exact_mod_cast e
  cases t with
  | zero => norm_num at f ⊢; omega
  | succ k => rw [pow_succ] at f; simp; omega

theorem Cheapest.charge (h : Cheapest B y x) (p : Path t j x y)
    (b : j ≤ B) (u : 3^j ≤ y) : Descent.correction t x ≤ j := by
  have a := (Descent.stays_iff (high_input p u)).mp
    (fun i l => h.stays p b i (by omega))
  have f := Descent.correction_charge (k := t)
    (fun i l => a.trans (Descent.low_le (show i ≤ t-1 by omega)))
  rwa [one_mul,p.2] at f

end
end Contacts
end ConjectureLab.Collatz
