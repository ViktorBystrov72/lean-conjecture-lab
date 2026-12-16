module

public import ConjectureLab.CollatzDigitLabels
public import ConjectureLab.CollatzSyncDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The empirical joint law of the two first-arrival counts

An input that does not reach one contributes zero to every test.
Throughout, the normalizing factor is the number of all positive inputs.
-/

@[expose] public section
namespace ConjectureLab.Collatz.ClockLaw
open Finset Fusion Synchronization
open scoped Classical
noncomputable section

abbrev Test := ℕ → ℕ → Prop

def shift (S : Test) (p q : ℕ) : Test := fun t d => S (t+p) (d+q)

def event (S : Test) (x : ℕ) : Prop := ∃ t d, First t d x 1 ∧ S t d

def obs (S : Test) (x : ℕ) : ℝ := mark (event S x)

def count (S : Test) (N : ℕ) : ℝ := ∑ i ∈ range N, obs S (i+1)

def freq (S : Test) (N : ℕ) : ℝ := count S N/N

variable {S R : Test} {N p q i j t d x y : ℕ}

theorem shift_add (S : Test) (p q i j : ℕ) :
    shift (shift S p q) i j = shift S (p+i) (q+j) := by
  funext t d
  unfold shift
  rw [Nat.add_assoc,Nat.add_assoc,Nat.add_comm i,Nat.add_comm j]

theorem shift_zero (S : Test) : shift S 0 0 = S := rfl

theorem event_iff (S : Test) (v : First t d x 1) : event S x ↔ S t d := by
  refine ⟨?_,fun h => ⟨_,_,v,h⟩⟩
  rintro ⟨i,j,q,u⟩
  obtain ⟨rfl,rfl⟩ := Digit.first_unique v q
  exact u

theorem obs_of_first (S : Test) (v : First t d x 1) : obs S x = mark (S t d) := by
  rw [obs,event_iff S v]

private theorem from_clock (a : 0 < x) (S : Test) :
    event S x ↔ ∃ t d, Delays.Clock x t d ∧ S t d := by
  refine ⟨?_,fun ⟨_,_,h,r⟩ => ⟨_,_,h.first,r⟩⟩
  rintro ⟨t,d,h,r⟩
  obtain ⟨i,j,v⟩ := Delays.exists_clock a ⟨_,h.2.1⟩
  obtain ⟨rfl,rfl⟩ := Digit.first_unique h v.first
  exact ⟨_,_,v,r⟩

theorem same_obs (S : Test) (a : 0 < x) (b : 0 < y) (h : Same x y) :
    obs S x = obs S y := by
  rw [obs,obs,from_clock a,from_clock b]
  simp only [h.2.2.1]

theorem obs_diff (S R : Test) (x y : ℕ) : |obs S x-obs R y| ≤ 1 := by
  unfold obs
  rw [abs_le]
  constructor <;> linarith only [mark_nonneg (event S x),mark_le (event S x),
    mark_nonneg (event R y),mark_le (event R y)]

theorem next_first (a : 1 < x) (v : First t d (shortcut x) 1) :
    First (1+t) ((if x%2=0 then 0 else 1)+d) x 1 := by
  let e := if x%2=0 then 0 else 1
  have p : Partners.Path 1 e x (shortcut x) := ⟨rfl,by simp [oddSteps,e]⟩
  have z := p.join v.1
  refine ⟨z,by rw [← z.2,Periods.expand,z.1],?_⟩
  by_cases f : x%2=0
  · rw [ite_eq_left f,show 1+t+(0+d)=t+d+1 by omega]
    apply AboveUntil.next a
    rw [show step x = shortcut x by simp [step,shortcut,f]]
    exact v.2.2
  rw [ite_eq_right f,show 1+t+(1+d)=t+d+2 by omega]
  apply AboveUntil.next a
  apply AboveUntil.next (by simp [step,f]; omega)
  have g : (3*x+1)%2=0 := by omega
  rw [show step (step x) = shortcut x by simp [step,shortcut,f,g]]
  exact v.2.2

theorem next_obs (S : Test) (a : 1 < x) :
    obs S x = obs (shift S 1 (if x%2=0 then 0 else 1)) (shortcut x) := by
  by_cases h : ReachesOne step (shortcut x)
  · have p : 0 < shortcut x := by unfold shortcut; split <;> omega
    obtain ⟨i,j,v⟩ := Digit.first_of_reaches p h
    rw [obs_of_first _ (next_first a v),obs_of_first _ v,shift,
      add_comm 1,add_comm _ j]
  have f (y : ℕ) (R : Test) (e : ¬ReachesOne step y) : obs R y = 0 := by
    apply no
    rintro ⟨_,_,v,_⟩
    exact e ⟨_,v.2.1⟩
  exact (f x S (fun q => h (reachesOne_of_shortcut_meeting (k:=0) (l:=1) rfl q))).trans
    (f _ _ h).symm

theorem even_obs (S : Test) (x : ℕ) :
    obs S (2*x+2) = obs (shift S 1 0) (x+1) := by
  have e : (2*x+2)%2=0 := by omega
  have v : shortcut (2*x+2) = x+1 := by simp only [shortcut,ite_eq_left e]; omega
  rw [next_obs S (by omega),ite_eq_left e,v]

theorem odd_obs (S : Test) (a : 0 < x) :
    obs S (2*x+1) = obs (shift S 1 1) (3*x+2) := by
  have e : (2*x+1)%2 ≠ 0 := by omega
  have v : shortcut (2*x+1) = 3*x+2 := by simp only [shortcut,ite_eq_right e]; omega
  rw [next_obs S (by omega),ite_eq_right e,v]

end
end ConjectureLab.Collatz.ClockLaw
