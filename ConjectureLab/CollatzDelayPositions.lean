module

public import ConjectureLab.CollatzDelayCorrection
public import ConjectureLab.CollatzDelayCrossing
public import ConjectureLab.CollatzPositionSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An equation for a first visit with no earlier-visit tests
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Delays

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Fusion Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

open Positions

/-- The offset equation with a fixed start and target, with no modular ambiguity. -/
theorem path_exact :
    Path t d x y ↔ ∃ w, Pattern t d w ∧ 3^d*x+w = 2^t*y := by
  refine ⟨Positions.of_path,?_⟩
  rintro ⟨w,q,e⟩
  obtain ⟨z,r,_,h⟩ := q.realize (a:=0) (b:=x) (v:=y) (by rw [e])
  have u : z=x := Nat.eq_of_mul_eq_mul_left (by positivity)
    (Nat.add_right_cancel (h.trans e.symm))
  exact u ▸ r

theorem ends_even (h : shortcut y = 1) : y = 2 := by
  unfold shortcut at h
  split at h <;> omega

theorem ends_four (p : 1 < y) (h : shortcut y = 2) : y = 4 := by
  unfold shortcut at h
  split at h <;> omega

theorem Clock.last_even (c : Clock x t d) :
    Path (t-2) d x (2^(t-(t-2))) := by
  have a := c.path.1
  have b := c.path.2
  match t with
  | 0 => exact c.path
  | 1 =>
    have v := ends_even a
    subst x
    have : d = 0 := b.symm
    subst d
    exact ⟨rfl,rfl⟩
  | j+2 =>
    rw [show j+2=j+1+1 by rfl,shortcut_orbit_add,shortcut_orbit_add j 1] at a
    have q := ends_even (y:=orbit shortcut (j+1) x)
      (by rw [shortcut_orbit_add j 1]; exact a)
    rw [shortcut_orbit_add] at q
    have z := ends_four (c.before (by omega : j < j+2)) q
    rw [oddSteps_add,z,show oddSteps 2 4=0 by rfl,add_zero] at b
    rw [Nat.add_sub_cancel,Nat.add_sub_cancel_left]
    exact ⟨z,b⟩

theorem earlier_impossible (p : 0 < x) (h : orbit grow d x = 2^t)
    (e : oddSteps (t-2) x = d) (u : j < d) (s : ℕ) :
    orbit grow j x ≠ 2^s := by
  intro a
  obtain ⟨b,rfl⟩ : ∃ b, d=j+(b+1) := ⟨d-j-1,by omega⟩
  rw [grow_add,a,grow_powers] at h
  have v := Nat.pow_right_injective (by decide : 2 ≤ 2) h
  have w : Path s j x 1 := Frontier.path_to_odd p (by rw [a,mul_one]) (by decide)
  rw [show t-2=s+2*b by omega,oddSteps_add,w.1,w.2,(one_laps b).1] at e
  omega

/-- Forbidding odd inputs at the final two positions removes all later laps at one.
When t is 0 or 1 the pattern must be empty. -/
theorem clock_iff_sum (p : 0 < x) :
    Clock x t d ↔ ∃ w, Pattern (t-2) d w ∧ 3^d*x+w = 2^t := by
  have v : 2^(t-2)*2^(t-(t-2))=2^t := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.sub_le _ _)]
  rw [← v,← path_exact]
  refine ⟨Clock.last_even,fun q => ?_⟩
  have h := (Frontier.image_of_path q).trans v
  exact ⟨p,h,fun _ u => earlier_impossible p h q.2 u⟩

theorem sum_formula (p : 0 < x) :
    Arrival x D ↔ ∃ t d w, D=t+d ∧ Pattern (t-2) d w ∧ 3^d*x+w = 2^t := by
  rw [Arrival,first_iff p]
  constructor
  · rintro ⟨t,d,c,e⟩
    obtain ⟨w,f,g⟩ := (clock_iff_sum p).mp c
    exact ⟨t,d,w,e,f,g⟩
  rintro ⟨t,d,w,e,f,g⟩
  exact ⟨t,d,(clock_iff_sum p).mpr ⟨w,f,g⟩,e⟩

theorem Clock.late (c : Clock x t d) (l : t ≤ s) :
    orbit shortcut s x ≤ 2 := by
  rcases (show s=t+2*((s-t)/2) ∨ s=t+2*((s-t)/2)+1 by omega) with e|e
  · rw [e,(c.laps ((s-t)/2)).2]
    decide
  rw [e,shortcut_orbit_add,(c.laps ((s-t)/2)).2]
  decide

/-- With the full set of positions a return to x > 2 would give
a genuine counterexample. The period need not be least. -/
theorem cycle_test (p : 2 < x) (u : 0 < t) (a : Pattern t d b)
    (e : 3^d*x+b=2^t*x) : orbit step (t+d) x = x ∧ ¬ ReachesOne step x := by
  have q := path_exact.mpr ⟨b,a,e⟩
  refine ⟨by rw [← q.2,Periods.expand,q.1],fun h => ?_⟩
  obtain ⟨i,j,c⟩ := exists_clock (by omega : 0 < x) h
  have b := c.late (show i ≤ t*i from Nat.le_mul_of_pos_left i u)
  rw [Periods.returns_mul q.1] at b
  omega

end
end Delays
end ConjectureLab.Collatz
