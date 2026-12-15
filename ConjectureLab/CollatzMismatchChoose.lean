module

public import ConjectureLab.CollatzMismatchSearch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The binary search locates the unique maximizing index
-/

@[expose] public section
namespace ConjectureLab.Collatz.Mismatch

open Filter Finset LeadTrit Real Periods RecordSteps
open Palindrome (rank residue ones)

noncomputable section

variable {x y t d s i j k m n p q u v r w : ℕ}

def chooseShift (x p u q v : ℕ) := slot p q (cut x p u q v)

theorem maximizer (h : Neighbor p u q v) (a : 0 < x)
    (g : below x p u q v j = true) (e : below x p u q v (j+1) = false) :
    Peak x p (slot p q j) := by
  obtain ⟨l,b⟩ := (below_iff h a j).mp g
  refine ⟨slot_lt h _,fun i w => ?_⟩
  let z := i*u%p
  have d : z < p := Nat.mod_lt _ (h.pos.trans h.short)
  have f : slot p q z = i := slot_inverse h w
  rw [phase_add a b,← f]
  rcases lt_trichotomy z j with r|r|r
  · exact (phase_le a _).trans (add_le_add_right (ordered h r l).le _)
  · rw [r,phase_add a b]
  have u : log 3 ≤ phaseOf x + residue (slot p q z) := by
    by_contra! c
    have v : residue (slot p q (j+1)) ≤ residue (slot p q z) := by
      rcases (show j+1 ≤ z from r).eq_or_lt with t|t
      · rw [t]
      exact (ordered h t d).le
    have t := (below_iff h a (j+1)).mpr ⟨by omega,by linarith only [v,c]⟩
    simp [e] at t
  have c : 0 ≤ residue (slot p q j) := (Palindrome.rank_iff (t:=slot p q j) |>.mp rfl).1
  exact (phase_wrap a u).le.trans (le_add_of_nonneg_right c)

theorem chosen (h : Neighbor p u q v) (a : 0 < x) :
    Peak x p (chooseShift x p u q v) :=
  maximizer h a (cut_spec h a).2.1 (cut_spec h a).2.2

theorem phase_injective (a : 0 < x) {i j : ℕ}
    (e : phaseOf (2^i*x) = phaseOf (2^j*x)) : i = j := by
  have g : gap i (Nat.log 3 (2^i*x)) = gap j (Nat.log 3 (2^j*x)) := by
    rw [gap,gap]
    linarith only [scaled a i,scaled a j,e]
  rcases lt_trichotomy i j with l|l|l
  · exact False.elim (gap_ne l _ _ g)
  · exact l
  exact False.elim (gap_ne l _ _ g.symm)

theorem Peak.unique (a : 0 < x) (f : Peak x p r) (g : Peak x p w) : r=w :=
  phase_injective a ((g.best _ f.index).antisymm (f.best _ g.index))

end
end ConjectureLab.Collatz.Mismatch
