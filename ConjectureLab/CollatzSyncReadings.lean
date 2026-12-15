module

public import ConjectureLab.CollatzSyncCapacity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Identical infinite readings and identical first-arrival tests across a whole block
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

open BinaryReadings Delays Fusion
variable {D : ℕ}

/-- All first-visit statements agree, including the case where no visit exists. -/
def Same (x y : ℕ) : Prop :=
  reading x = reading y ∧
  (ReachesOne step x ↔ ReachesOne step y) ∧
  (∀ j d, Clock x j d ↔ Clock y j d) ∧
  ∀ N, Arrival x N ↔ Arrival y N

theorem same_of_meet (h : Meet s x y) (l : 9*2^s ≤ x) (p : 0 < y) : Same x y := by
  have q : 0 < x := lt_of_lt_of_le (by positivity) l
  have e := agree h l
  refine ⟨e,?_,fun j d => ?_,fun N => ?_⟩
  · rw [by_lengths q,by_lengths p]
    simp only [signal,e]
  · rw [decode q,decode p]
    simp only [onset,signal,e]
  rw [visit q,visit p]
  simp only [onset,signal,e]

def Together (s D x : ℕ) := Run s x D ∧ ∀ i ≤ D, Same x (x+i)

theorem together (h : Run s x D) (l : 9*2^s ≤ x) : Together s D x := by
  have p : 0 < x := lt_of_lt_of_le (by positivity) l
  exact ⟨h,fun i b => same_of_meet (h i b) l (by omega)⟩

def exception (s D x : ℕ) := mark (¬Together s D x)

theorem exception_le (s D x : ℕ) :
    exception s D x ≤ failure s D x + mark (x < 9*2^s) := by
  by_cases h : x < 9*2^s
  · rw [yes h]
    exact (mark_le _).trans (le_add_of_nonneg_left (mark_nonneg _))
  exact le_add_of_le_of_nonneg (mark_mono fun b r => b (together r (le_of_not_gt h)))
    (mark_nonneg _)

end
end ConjectureLab.Collatz.Synchronization
