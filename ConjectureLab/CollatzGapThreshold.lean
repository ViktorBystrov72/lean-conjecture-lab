module

public import ConjectureLab.CollatzGapLogarithm
public import ConjectureLab.CollatzGapPrediction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounding the least uniform meeting time from both sides
-/

@[expose] public section
namespace ConjectureLab.Collatz.LongGap

open Partners Filter

noncomputable section

open Coalescence SparseGap

variable {t d M x : ℕ}

theorem finite (d : ℕ) : ∃ t, ¬Apart d t := by
  refine ⟨horizon d,?_⟩
  rintro ⟨x,_,a,b,c⟩
  exact c (Coalescence.adjacent a b le_rfl)

open scoped Classical in
/-- The least time with no counterexample among positive neighbours. -/
def threshold (d : ℕ) := Nat.find (finite d)

theorem apart_iff : Apart d t ↔ t < threshold d := by
  classical
  refine ⟨fun p => ?_,fun l => by_contra (fun z => Nat.find_min (finite d) l z)⟩
  by_contra! l
  exact Nat.find_spec (finite d) (p.down l)

theorem threshold_pos (d : ℕ) : 0 < threshold d := by
  apply apart_iff.mp
  refine ⟨1,by decide,Nat.zero_le _,Nat.zero_le _,?_⟩
  exact fun h => (by decide : (1:ℕ) ≠ 2) h.1

theorem at_threshold (p : 0 < x) (u : oddSteps t x ≤ d)
    (v : oddSteps t (x+1) ≤ d) (l : threshold d ≤ t) : Meet t x (x+1) := by
  by_contra f
  exact l.not_gt (apart_iff.mp ⟨x,p,u,v,f⟩)

theorem unconditional_upper (d : ℕ) : threshold d ≤ horizon d := by
  by_contra! l
  obtain ⟨_,_,a,b,f⟩ := apart_iff.mpr l
  exact f (Coalescence.adjacent a b le_rfl)

theorem threshold_lower (M : ℕ) :
    ∀ᶠ d : ℕ in atTop, M*Nat.log 2 d*d < (M+1)*threshold d := by
  filter_upwards [logarithmic M] with d p
  rw [mul_comm (M+1)]
  exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos M)).mp (apart_iff.mp p)

theorem conditional_upper (R : Sparse.RationalCase) (M : ℕ) :
    ∀ᶠ d : ℕ in atTop, M*threshold d < d^2 := by
  filter_upwards [fast R (2*M),superlinear 1,eventually_ge_atTop 1] with d p w z
  have l : d < threshold d := by simpa using apart_iff.mp w
  obtain ⟨x,_,u,v,h⟩ := apart_iff.mpr (by omega : threshold d-1 < threshold d)
  have e := p (b:=0) (by simp [Nat.dist]) u v h
  rw [Nat.sub_zero,mul_assoc] at e
  have b := Nat.mul_le_mul_left M (by omega : threshold d ≤ 2*(threshold d-1))
  rw [mul_left_comm] at b
  exact b.trans_lt e

end
end ConjectureLab.Collatz.LongGap
