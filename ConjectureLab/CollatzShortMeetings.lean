module

public import ConjectureLab.CollatzShortRows
public import ConjectureLab.CollatzContactTransport
import Mathlib.Tactic.Ring

/-!
# First simultaneous meetings in the two exceptional progressions
-/

@[expose] public section
namespace ConjectureLab.Collatz.Histories

open Partners Frontier DyadicMin Delays

variable {x t m : ℕ}

/-- Three ordinary steps before the meeting the order of the neighbours
has reversed. The value 4m occurs inside a shortcut, just after the
nineteenth odd input. The other value 4m+1 is a shortcut endpoint. -/
def Before (x t m : ℕ) : Prop :=
  ¬2 ∣ m ∧ oddSteps t x = 18 ∧ 3*orbit shortcut t x+1 = 4*m ∧
    Path t 19 (x-1) (4*m+1)

private theorem Before.shift (a : Before x t m) (i : ℕ) :
    Before (2^(t+3)*i+x) t (3^19*(2*i)+m) := by
  have o := a.1
  have pos : 0 < x := by
    have := Peaks.source_pos (by omega : 0 < 4*m+1) a.2.2.2.1
    omega
  unfold Before
  rw [Nat.add_sub_assoc pos,pow_add,mul_assoc,oddSteps_affine,orbit_shortcut_affine,a.2.1]
  have q := translate a.2.2.2 (8*i)
  refine ⟨by rw [mul_left_comm]; omega,rfl,?_,q.1.trans ?_,q.2⟩
  · have := a.2.2.1
    omega
  ring

theorem beforeA (i : ℕ) :
    Before (2^33*i+389087225) 30 (3^19*(2*i)+105290929) := by
  have a : Before 389087225 30 105290929 := by
    unfold Before Partners.Path
    decide +kernel
  exact a.shift i

theorem beforeB (i : ℕ) :
    Before (2^32*i+3680763897) 29 (3^19*(2*i)+1992103669) := by
  have a : Before 3680763897 29 1992103669 := by
    unfold Before Partners.Path
    decide +kernel
  exact a.shift i

private theorem ordinary_add (a b n : ℕ) :
    orbit step (a+b) n = orbit step b (orbit step a n) := by
  induction a generalizing n with
  | zero => simp [orbit]
  | succ a ih => rw [Nat.succ_add]; exact ih _

/-- Equality at the same ordinary time first occurs at step 52 or 51. -/
theorem Before.meet (a : Before x t m) :
    IsLeast {j | orbit step j x = orbit step j (x-1)} (t+19+3) ∧
    orbit step (t+19+3) x = 3*m+1 := by
  have u : orbit step (t+19) x = 4*m := by
    have e := a.2.2.1
    rw [show t+19=t+18+1 by omega,ordinary_add,← a.2.1,Periods.expand]
    change step (orbit shortcut t x) = 4*m
    rwa [step,ite_eq_right (by omega)]
  have v : orbit step (t+19) (x-1) = 4*m+1 := by
    rw [← a.2.2.2.2,Periods.expand,a.2.2.2.1]
  have o := a.1
  have p : orbit step (t+19+2) x = m := by
    rw [ordinary_add,u]
    simp [orbit,step,show 4*m%2=0 by omega,show 4*m/2 = 2*m by omega]
  have q : orbit step (t+19+2) (x-1) = 6*m+2 := by
    rw [ordinary_add,v]
    simp [orbit,step,show (4*m+1)%2≠0 by omega,show (3*(4*m+1)+1)%2=0 by omega]
    omega
  have f : orbit step (t+19+3) x = 3*m+1 := by
    rw [show t+19+3=t+19+2+1 by omega,ordinary_add,p]
    simp [orbit,step,show m%2≠0 by omega]
  refine ⟨⟨?_,?_⟩,f⟩
  · change orbit step (t+19+3) x = orbit step (t+19+3) (x-1)
    rw [f,show t+19+3=t+19+2+1 by omega,ordinary_add,q]
    simp [orbit,step,show (6*m+2)%2=0 by omega]
    omega
  intro j e
  change orbit step j x = orbit step j (x-1) at e
  by_contra! h
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show j ≤ t+19+2 by omega)
  rw [hk,ordinary_add,e,← ordinary_add,← hk,q] at p
  omega

/-- Both neighbours have identical ordinary first-visit times, including
the possibility that neither has a first visit. -/
theorem Blocked.arrival (a : Blocked x) (D : ℕ) :
    Arrival x D ↔ Arrival (x-1) D := by
  obtain ⟨t,y,big,p,q⟩ := a.meeting
  rw [Contacts.arrival_iff p big,Contacts.arrival_iff q big]

set_option maxRecDepth 4096 in
/-- An explicit first arrival above the independent search target.
The second neighbour follows by equality of first-visit times. -/
theorem above_lane :
    Arrival (2^72+8979021817) 566 ∧ Arrival (2^72+8979021816) 566 := by
  have b : Blocked (2^72+8979021817) := .inl (by decide)
  have c : Clock (2^72+8979021817) 375 191 := by
    apply from_four (t:=373) (by decide)
    unfold Partners.Path
    decide +kernel
  exact ⟨c.first.2,(b.arrival 566).mp c.first.2⟩

end ConjectureLab.Collatz.Histories
