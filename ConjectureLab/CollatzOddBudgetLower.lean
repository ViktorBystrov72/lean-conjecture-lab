module

public import ConjectureLab.CollatzOddBudgetAdaptive
public import ConjectureLab.CollatzGapComplete
import Mathlib.Tactic.Positivity

/-!
# A uniform lower bound on the number of leading bits

A pair of neighbours still apart at time t can be put in the t+1
bit octave. The budget rules out a carry through more than M+1 low
positions. Their disagreement survives any common zero padding.
-/

@[expose] public section
namespace ConjectureLab.Collatz.OddBudget

open Partners LongGap Filter

variable {x y z q W M t R b a u : ℕ}

/-- Inputs of bit length q+R+1 with the same R+1 visible bits and
different labels at q+R. -/
def Ambiguous (M R q : ℕ) : Prop :=
  ∃ x y W, 2^(q+R) ≤ x ∧ x < y ∧ y < 2^(q+R+1) ∧
    2^q*W ≤ x ∧ y < 2^q*(W+1) ∧
    oddSteps (q+R) x ≤ M ∧ oddSteps (q+R) y ≤ M ∧ ¬Meet (q+R) x y

theorem meeting_lift (t u x y : ℕ) :
    Meet t (2^t*u+x) (2^t*u+y) ↔ Meet t x y := by
  unfold Meet
  rw [oddSteps_affine,oddSteps_affine,orbit_shortcut_affine,orbit_shortcut_affine]
  constructor
  · rintro ⟨e,r⟩
    rw [r] at e
    exact ⟨Nat.add_left_cancel e,r⟩
  rintro ⟨e,r⟩
  rw [e,r]
  exact ⟨rfl,rfl⟩

theorem last_bit (l : M+1 ≤ t) (v : oddSteps t x ≤ M) :
    x % 2^(M+1)+1 < 2^(M+1) := by
  have r := Nat.mod_lt x (Nat.two_pow_pos (M+1))
  by_contra! bad
  have e : x ≡ 2^(M+1)-1 [MOD 2^(M+1)] := by
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt (by omega : 2^(M+1)-1 < 2^(M+1))]
    omega
  have f := (oddSteps_mono l x).trans v
  rw [same_count e,Positions.all_odd] at f
  omega

theorem ambiguous (p : Apart M t) (l : M+1 ≤ t) :
    Ambiguous M (t-(M+1)) (M+1) := by
  obtain ⟨v,_,u,b,h⟩ := p
  let r := v%2^t
  let x := 2^t*1+r
  have e : v = 2^t*(v/2^t)+r := (Nat.div_add_mod v (2^t)).symm
  rw [e,oddSteps_affine] at u
  rw [e,add_assoc,oddSteps_affine] at b
  rw [e,add_assoc,meeting_lift] at h
  have f : oddSteps t x ≤ M := by unfold x; rwa [oddSteps_affine]
  have g : oddSteps t (x+1) ≤ M := by unfold x; rwa [add_assoc,oddSteps_affine]
  have s : ¬Meet t x (x+1) := by unfold x; rwa [add_assoc,meeting_lift]
  have a : r+1 < 2^t := by
    have i := Nat.mod_lt v (Nat.two_pow_pos t)
    have z := last_bit l u
    by_contra! bad
    have m : r+1=2^t := by unfold r at *; omega
    have c : 2^(M+1) ∣ r+1 := m.symm ▸ Nat.pow_dvd_pow 2 l
    have w := Nat.mod_eq_zero_of_dvd c
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by have := Nat.two_pow_pos M
                                          rw [pow_succ']; omega : 1 < 2^(M+1)),
      Nat.mod_eq_of_lt z] at w
    omega
  have low := Nat.div_add_mod x (2^(M+1))
  have high := last_bit l f
  unfold Ambiguous
  rw [Nat.add_sub_cancel' l]
  refine ⟨x,x+1,x/2^(M+1),?_,by omega,?_,?_,?_,f,g,s⟩
  · unfold x
    omega
  · rw [pow_succ']
    unfold x
    omega
  · omega
  rw [Nat.mul_succ]
  omega

theorem Ambiguous.pad (p : Ambiguous M R q) (b : ℕ) : Ambiguous M R (b+q) := by
  obtain ⟨x,y,W,l,e,h,f,g,u,v,s⟩ := p
  refine ⟨2^b*x,2^b*y,W,?_,Nat.mul_lt_mul_of_pos_left e (Nat.two_pow_pos b),?_,?_,?_,?_⟩
  · rw [add_assoc,pow_add]
    exact Nat.mul_le_mul_left _ l
  · rw [add_assoc,add_assoc,pow_add]
    exact Nat.mul_lt_mul_of_pos_left h (Nat.two_pow_pos b)
  · rw [pow_add,mul_assoc]
    exact Nat.mul_le_mul_left _ f
  · rw [pow_add,mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left g (Nat.two_pow_pos b)
  rw [add_assoc,oddSteps_add b,oddSteps_add b,(halves b x).1,(halves b x).2,
    (halves b y).1,(halves b y).2,zero_add,zero_add]
  refine ⟨u,v,?_⟩
  rwa [Meet,oddSteps_add b,oddSteps_add b,shortcut_orbit_add b,shortcut_orbit_add b,
    (halves b x).1,(halves b x).2,(halves b y).1,(halves b y).2,zero_add,zero_add]

/-- A lower bound for predicting both labels. It does not claim that
the two ultimate first-visit times differ. -/
theorem lower_rows (k : ℕ) :
    ∀ᶠ M : ℕ in atTop, ∀ t, M+1 ≤ t → t ≤ k*Nat.log 2 M*M/(k+1) →
      ∀ b, Ambiguous M (t-(M+1)) (b+(M+1)) := by
  filter_upwards [logarithmic k] with M p
  intro t l h b
  exact (ambiguous (p.down h) l).pad b

end ConjectureLab.Collatz.OddBudget
