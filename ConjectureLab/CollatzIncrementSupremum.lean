module

public import ConjectureLab.CollatzIncrementEnvelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict approximation of the inverse limit by paths with a unit source
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open InverseMass

theorem remove_first (o : ¬2 ∣ x) (p : Path (t+1) (d+1) x z) :
    ¬3 ∣ shortcut x ∧ Path t d (shortcut x) z ∧
      score (d+1) (t+1) x z = score d t (shortcut x) z + gain (t+1) (d+1) / 3 := by
  have e : x%2 = 1 := by omega
  have b : 2*shortcut x = 3*x+1 := by simp [shortcut,e]; omega
  have a := p.2
  simp [oddSteps,e] at a
  refine ⟨by omega,⟨p.1,a⟩,?_⟩
  have v : 2*(shortcut x:ℝ) = 3*x+1 := by exact_mod_cast b
  simp only [score_gain,gain_add,show gain 1 1 = 3/2 by norm_num [gain]]
  linarith only [congrArg (fun z => gain t d * z) v]

/-- A depth-d optimizer, after its first shortcut, supplies an admissible
lower bound for the limiting correction. -/
theorem approximate (u : ¬3 ∣ z) (d : ℕ) :
    ∃ t x, ¬3 ∣ x ∧ Path t d x z ∧
      correction (d+1) z = score d t x z + weight (d+1) z / 3 := by
  obtain ⟨x,p⟩ := opt_at (Nat.succ_pos d) u
  have a := p.path.2.symm.trans_le (oddSteps_le _ _)
  obtain ⟨t,h⟩ := Nat.exists_eq_succ_of_ne_zero ((Nat.succ_pos d).trans_le a).ne'
  rw [correction_eq p,weight,h]
  rw [h] at p
  exact ⟨_,_,remove_first p.odd p.path⟩

def scores (z : ℕ) : Set ℝ :=
  {c | ∃ d t x, ¬3 ∣ x ∧ Path t d x z ∧ c = score d t x z}

theorem ceiling_lub (u : ¬3 ∣ z) : IsLUB (scores z) (ceiling z) := by
  constructor
  · rintro _ ⟨d,t,x,h,p,rfl⟩
    exact unit_score h p
  intro c h
  have a := correction_limit u
  have b := ((converges u).tendsto_atTop_zero.div_const 3).const_add c
  rw [zero_div,add_zero] at b
  refine le_of_tendsto_of_tendsto a b ?_
  filter_upwards [eventually_gt_atTop 0] with d l
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  obtain ⟨t,x,v,p,e⟩ := approximate u i
  rw [e]
  exact add_le_add (h ⟨i,t,x,v,p,rfl⟩) (div_le_div_of_nonneg_right (weight_le l u) (by norm_num))

theorem ceiling_test (u : ¬3 ∣ z) {c : ℝ} :
    c < ceiling z ↔ ∃ d t x, ¬3 ∣ x ∧ Path t d x z ∧ c < score d t x z := by
  constructor
  · intro h
    by_contra! b
    refine h.not_ge ((ceiling_lub u).2 ?_)
    rintro _ ⟨d,t,x,v,p,rfl⟩
    exact b d t x v p
  rintro ⟨_,_,_,v,p,l⟩
  exact l.trans (strict_unit v p)

end
end ConjectureLab.Collatz.Increments
