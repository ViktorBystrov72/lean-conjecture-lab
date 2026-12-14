module

public import ConjectureLab.CollatzGapArrivals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disjoint initial segments on the ordinary Collatz clock
-/

@[expose] public section
namespace ConjectureLab.Collatz.LongGap

open Partners Filter

noncomputable section

open Delays

variable {d N D : ℕ}

def nextState (x : ℕ) := if x%2=0 then x/2 else x

theorem next_step (x : ℕ) : nextState (step x) = nextState x ∨
    nextState (step x) = shortcut (nextState x) := by
  by_cases e : x%2=0
  · by_cases l : (x/2)%2=0
    · right
      simp [step,shortcut,nextState,e,l]
    left
    simp [step,nextState,e,l]
  right
  have l : (3*x+1)%2=0 := by omega
  simp [step,shortcut,nextState,e,l]

theorem last_step (f : ℕ → ℕ) (i x : ℕ) : orbit f (i+1) x = f (orbit f i x) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => exact ih (f x)

theorem bridge (i x : ℕ) :
    ∃ j ≤ i+1, orbit shortcut j x = nextState (orbit step i x) := by
  induction i with
  | zero =>
    by_cases e : x%2=0
    · exact ⟨1,le_rfl,by simp [orbit,shortcut,nextState,e]⟩
    exact ⟨0,by decide,by simp [orbit,nextState,e]⟩
  | succ i ih =>
    obtain ⟨j,l,f⟩ := ih
    rw [last_step step]
    rcases next_step (orbit step i x) with r|r
    · exact ⟨j,by omega,f.trans r.symm⟩
    exact ⟨j+1,by omega,by rw [last_step,f,r]⟩

theorem Late.ordinary (p : Late d N D) :
    ∃ x, 0 < x ∧ Arrival x D ∧ Arrival (x+1) D ∧
      ∀ i < N, ∀ j < N, orbit step i x ≠ orbit step j (x+1) := by
  obtain ⟨x,t,rfl,_,u,v,w⟩ := p
  refine ⟨x,u.pos,u.first.2,v.first.2,?_⟩
  intro i a j b e
  obtain ⟨k,f,r⟩ := bridge i x
  obtain ⟨l,g,s⟩ := bridge j (x+1)
  exact w k (by omega) l (by omega) (by rw [r,s,e])

end
end ConjectureLab.Collatz.LongGap
