module

public import ConjectureLab.CollatzTallyWitness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A small lower bound for orbits missing one

Use descent for positive inputs below 8192. Only the residue 3
modulo 4 requires more than two steps. The finite check supplies
the height hypothesis of the prefix window, independently of any
external computational verification.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Tally
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation

variable {x n i : ℕ}

/-- Does the next segment starting at x go below n? -/
def falls (n : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x < n)
  | j+1, x => if x < n then true else falls n j (shortcut x)

theorem falls_spec {t : ℕ} (yes : falls n t x = true) :
    ∃ j ≤ t, orbit shortcut j x < n := by
  induction t generalizing x with
  | zero => exact ⟨0,le_rfl,of_decide_eq_true yes⟩
  | succ t ih =>
    rw [falls] at yes
    split at yes
    · exact ⟨0,Nat.zero_le _,by assumption⟩
    · obtain ⟨j,lt,below⟩ := ih yes
      exact ⟨j+1,by omega,below⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem small_test : ∀ i : Fin 2048, falls (4*i.val+3) 81 (4*i.val+3) = true := by
  decide +kernel

theorem small_drop (large : 1 < n) (small : n < 8192) : ∃ j, orbit shortcut j n < n := by
  by_cases odd : n%4 = 3
  · let i : Fin 2048 := ⟨n/4,by omega⟩
    have h := small_test i
    rw [show 4*i.val+3 = n by unfold i; simp; omega] at h
    obtain ⟨j,_,lt⟩ := falls_spec h
    exact ⟨j,lt⟩
  by_cases even : n%2 = 0
  · refine ⟨1,?_⟩
    change shortcut n < n
    rw [shortcut,ite_eq_left even]
    omega
  refine ⟨2,?_⟩
  change shortcut (shortcut n) < n
  have e : shortcut n = (3*n+1)/2 := ite_eq_right even
  rw [e,shortcut,ite_eq_left (by omega)]
  omega

theorem small_reaches (pos : 0 < n) (small : n < 8192) : ReachesOne step n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases one : n = 1
    · exact ⟨0,one⟩
    obtain ⟨j,lt⟩ := small_drop (by omega : 1 < n) small
    exact reachesOne_of_shortcut_meeting (k := j) (l := 0) rfl
      (ih _ lt (shortcut_positive pos _) (lt.trans small))

theorem high_miss (pn : 0 < n) (miss : ¬ ReachesOne step n) (i : ℕ) :
    8192 ≤ orbit shortcut i n := by
  by_contra! lt
  exact miss (reachesOne_of_shortcut_meeting (k := i) (l := 0) rfl
    (small_reaches (shortcut_positive pn i) lt))

end
end Tally
end ConjectureLab.Collatz
