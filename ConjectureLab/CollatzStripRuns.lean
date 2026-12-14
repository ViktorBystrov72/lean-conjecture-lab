module

public import ConjectureLab.CollatzStripTrail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Consecutive odd inputs in reverse

The equation for an initial run of odd steps determines the whole
run. Every such inverse run stays inside the strip. Its first state
lies above the bottom quarter, and two odd steps put it at least at half.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace PrefixForest
open Finset

noncomputable section

open Choices Partners Savings Frontier Markers Separation Tally

variable {p u x y z k a b r s t : ℕ}

theorem Trail.join (h : Trail p u x a y) (g : Trail p u y b z) :
    Trail p u x (a+b) z := by
  refine ⟨?_,fun i hi => ?_⟩
  · rw [path,shortcut_orbit_add,show orbit shortcut a x = y from h.endpt]
    exact g.endpt
  · rcases le_total i a with e|e
    · exact h.inside i e
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le e
      rw [path,shortcut_orbit_add,show orbit shortcut a x = y from h.endpt]
      exact g.inside j (by omega)

def Run (b x y : ℕ) : Prop := 3^b * (x+1) = 2^b * (y+1)

theorem run_zero : Run 0 x y ↔ x=y := by simp [Run]

theorem run_next : Run (b+1) x y ↔ x%2=1 ∧ Run b (shortcut x) y := by
  have step (o : x%2=1) : 3*(x+1)=2*(shortcut x+1) := by
    have := odd_double o
    omega
  have eq : Run (b+1) x y ↔ 3^b * (3*(x+1)) = 2 * (2^b * (y+1)) := by
    rw [Run,pow_succ,pow_succ' 2,mul_assoc,mul_assoc]
  rw [eq]
  constructor
  · intro a
    have odd : x%2=1 := by
      have dv : 2 ∣ 3^b*(3*(x+1)) := ⟨_,a⟩
      have cop := (show Nat.Coprime 2 3 by decide).pow_right b
      have := cop.dvd_of_dvd_mul_left dv
      omega
    rw [step odd,mul_left_comm] at a
    exact ⟨odd,Nat.eq_of_mul_eq_mul_left (by decide) a⟩
  · rintro ⟨o,h⟩
    rw [step o,mul_left_comm,show 3^b*(shortcut x+1)=_ from h]

theorem Run.from_end (h : Run b x y) (g : Strip p u y) :
    Trail p u x b y ∧ oddSteps b x = b := by
  induction b generalizing x with
  | zero =>
    rw [run_zero] at h
    subst x
    exact ⟨g.refl,rfl⟩
  | succ b ih =>
    obtain ⟨o,r⟩ := run_next.mp h
    obtain ⟨t,c⟩ := ih r
    exact ⟨t.prepend (t.first.back_odd o),by simp [oddSteps,o,c]⟩

theorem Run.quarter (h : Run (b+1) x y) (g : Strip p u y) :
    2^p < 4*excess p u x :=
  (((run_next.mp h).2.from_end g).1.first).back_high (run_next.mp h).1

theorem Run.half (h : Run (b+2) x y) (g : Strip p u y) : 2^p ≤ 2*excess p u x := by
  obtain ⟨o,r⟩ := run_next.mp h
  have c := (r.from_end g).1.first
  exact le_of_not_gt (fun e => (r.quarter g).not_ge ((c.back_half o).mp e).le)

theorem Strip.divide (h : Strip p u z) (f : 2^a*excess p u z < 2^p) :
    Trail p u (2^a*z) a z ∧ oddSteps a (2^a*z) = 0 := by
  refine ⟨⟨(halves a z).1,?_⟩,(halves a z).2⟩
  intro i l
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [pow_add,mul_assoc,path,(halves i (2^d*z)).1]
  apply (h.scale_iff d).mpr
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (show d ≤ i+d by omega))) f

end
end PrefixForest
end ConjectureLab.Collatz
