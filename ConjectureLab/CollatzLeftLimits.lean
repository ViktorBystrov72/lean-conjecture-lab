module

public import ConjectureLab.CollatzLeftSharp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Approaching the critical rate from both sides

A high floor squeezes the rates of the two cycles against any
prescribed rational bracket of the critical rate. Both periods
become large, and the cycles must still meet.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CutPairs
open Finset

noncomputable section

open Choices Cuts

variable {A : ℕ → Prop} {X Z B Y F : ℕ → ℕ} {x y z w a b p q i j k H : ℕ}

variable {m r s n : ℕ}

theorem LowerCycle.same_period (c : LowerCycle A Z B q) (h : Region A)
    (f : LowerCycle A X F p) : p=q ∧ levels F p = levels B q := by
  have e := c.common h f
  have one : q ∣ p := (c.coprime h).dvd_of_dvd_mul_right (by rw [e]; exact dvd_mul_right _ _)
  have two : p ∣ q := (f.coprime h).dvd_of_dvd_mul_right (by rw [← e]; exact dvd_mul_right _ _)
  have eq := Nat.dvd_antisymm two one
  subst p
  exact ⟨rfl,Nat.mul_left_cancel c.long e.symm⟩

theorem high_test (over : 2^s < 3^r) (hi : 4^s ≤ m) : (2*m+1)^s < 3^r*m^s := by
  have pm : 0 < m := lt_of_lt_of_le (by positivity) hi
  have soft := soft_power (show 0 < 2*m by omega) s
  have one : 2^s*(2*m+2^s) < 3^r*(2*m) := by
    have e := Nat.mul_le_mul_right (2*m) over
    change (2^s+1)*(2*m) ≤ 3^r*(2*m) at e
    have sq : 2^s*2^s ≤ m := by rw [← mul_pow]; exact hi
    nlinarith only [sq,e,pm]
  apply Nat.lt_of_mul_lt_mul_left (a := 2^s*(2*m))
  calc
    _ = 2^s*(2*m*(2*m+1)^s) := by ring
    _ ≤ 2^s*((2*m+2^s)*(2*m)^s) := Nat.mul_le_mul_left _
      ((Nat.le_add_right _ _).trans soft)
    _ = 2^s*(2*m+2^s)*(2*m)^s := by ring
    _ < 3^r*(2*m)*(2*m)^s := Nat.mul_lt_mul_of_pos_right one (by positivity)
    _ = _ := by rw [mul_pow]; ring

theorem LowerCycle.approach (c : LowerCycle (Live m) Z B q)
    (over : 2^s < 3^r) (hi : 4^s ≤ m) : s*levels B q < r*q :=
  c.below (live_region (lt_of_lt_of_le (by positivity) hi) ⟨_,(c.inside 0).1⟩)
    (fun i => (c.inside i).1.floor) (high_test over hi)

theorem LowerCycle.longer (c : LowerCycle (Live m) Z B q) (hi : 4^s ≤ m) : s < q := by
  by_contra! bad
  have h := live_region (lt_of_lt_of_le (by positivity) hi) ⟨_,(c.inside 0).1⟩
  have e := c.approach (c.over h) ((Nat.pow_le_pow_right (by decide) bad).trans hi)
  rw [mul_comm] at e
  exact lt_irrefl _ e

theorem escape_pairs (inj : InjectiveOrbit n) (under : 3^a < 2^b) (over : 2^s < 3^r) (K : ℕ) :
    ∃ m X p Z B q, K < m ∧ Rim (Live m) X p ∧ LowerCycle (Live m) Z B q ∧
      K < p ∧ K < q ∧ a*p < b*weight X p ∧ 3^weight X p < 2^p ∧
      2^q < 3^levels B q ∧ s*levels B q < r*q ∧
      ∃ i < p, ∃ j < q, X i%2=0 ∧ Z j%2=1 ∧ X (i+1)=Z (j+1) ∧ X i+1=3^B j*Z j := by
  let m := K+1+4^K+3^a*2^b+4^s
  have pm : 0 < m := by unfold m; positivity
  obtain ⟨X,p,up⟩ := escape_forces inj pm
  have h := up.region pm
  obtain ⟨Z,B,q,c⟩ := lower_cycle h
  have hk : 0 < (4:ℕ)^K := by positivity
  have hs : 0 < (4:ℕ)^s := by positivity
  have mk : 4^K ≤ m := by unfold m; omega
  exact ⟨m,X,p,Z,B,q,by unfold m; omega,up,c,up.longer mk,c.longer mk,
    up.above under (by unfold m; omega),up.under,c.over h,
    c.approach over (by unfold m; omega),meet c h up⟩

end
end CutPairs
end ConjectureLab.Collatz
