module

public import ConjectureLab.CollatzDelayMiss
public import ConjectureLab.CollatzDelayShort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A finite bracket from the first threshold crossing
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Delays

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Fusion Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

def Alarm (s x : ℕ) : Prop := Cross s x ∧ ∀ j < s, ¬ Cross j x

theorem alarm_iff (p : 0 < x) :
    ReachesOne step x ↔ ∃ s, Alarm s x := by
  classical
  rw [cross_iff p]
  exact ⟨fun h => ⟨Nat.find h,Nat.find_spec h,fun _ a => Nat.find_min h a⟩,
    fun ⟨s,a⟩ => ⟨s,a.1⟩⟩

private theorem ordinary (a b x : ℕ) :
    orbit step (a+b) x = orbit step b (orbit step a x) := by
  induction a generalizing x with
  | zero => simp [orbit]
  | succ a ih => rw [Nat.succ_add]; exact ih _

theorem Cross.deadline (a : Cross s x) (p : 0 < x) :
    ∃ i ≤ s+oddSteps s x+261, orbit step i x = 1 := by
  obtain ⟨j,v,u⟩ := a.low
  obtain ⟨b,g,r⟩ := low_clock (shortcut_positive p j) u
  exact ⟨j+oddSteps j x+b,by have := oddSteps_mono v x; omega,
    by rw [ordinary,Periods.expand,r]⟩

theorem Alarm.by_time (a : Alarm s x) (c : Clock x t d)
    (l : d < 3233*j+101283) :
    s+oddSteps s x ≤ t+d+3*j := by
  have u : s ≤ t+2*j := by
    by_contra! e
    exact a.2 _ e (c.cross l)
  have := (oddSteps_mono u x).trans_eq (c.laps j).1
  omega

theorem Alarm.short (a : Alarm s x) (c : Clock x t d) (l : d < 101283) :
    s+oddSteps s x ≤ t+d := by
  simpa using a.by_time (j:=0) c (by simpa using l)

theorem Alarm.bounds (a : Alarm s x) (c : Clock x t d) :
    s+oddSteps s x ≤ t+d+3*(d/3233) ∧ t+d ≤ s+oddSteps s x+261 := by
  obtain ⟨i,u,e⟩ := a.1.deadline c.pos
  refine ⟨a.by_time c (by omega),?_⟩
  by_contra! b
  exact e.not_gt (c.first.2.2 i (u.trans_lt b))

theorem Alarm.interval (a : Alarm s x) (p : 0 < x) :
    ∃ D, Arrival x D ∧ 8357*(s+oddSteps s x) ≤ 8360*D ∧
      D ≤ s+oddSteps s x+261 := by
  obtain ⟨t,d,c⟩ := exists_clock p ((alarm_iff p).mpr ⟨s,a⟩)
  have b := a.bounds c
  have w := Nat.mul_le_mul_left (2^(84*d)) (show 1 ≤ x^53 from Nat.pow_pos p)
  rw [mul_one] at w
  have z := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (w.trans c.binary)
  exact ⟨_,c.first.2,by omega,b.2⟩

end
end Delays
end ConjectureLab.Collatz
