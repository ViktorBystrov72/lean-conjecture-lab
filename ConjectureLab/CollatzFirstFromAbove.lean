module

public import ConjectureLab.CollatzWideRuns
public import ConjectureLab.CollatzOrdinaryPeriods
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A small affine offset forces a first arrival from above

A path with normalized affine offset less than one has this
property on every suffix. Its shortcut states z satisfy 3z+1 > v
where v is the endpoint. Ending the path at 4x or higher, then
halving down to x, gives strict first arrival in ordinary time.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Fusion
open Finset

noncomputable section

open Partners Savings

open Frontier Positions

variable {t i j k L d a b v x y z w : ℕ}

theorem offset_floor (p : Pattern t d w) : 3^d ≤ 3*w+1 := by
  induction p with
  | nil => simp
  | @snoc k t d w _ _ ih =>
    rw [pow_succ]
    have := Nat.two_pow_pos k
    omega

/-- A tight path, including both its endpoints. -/
def Near (t d y v : ℕ) := Path t d y v ∧ 2^t*v < 3^d*y+2^t

theorem Near.start (p : Near t d y v) : v < 3*y+1 := by
  obtain ⟨w,h,e⟩ := of_path p.1
  have l : w < 2^t := by have := p.2; omega
  have q : 3^d ≤ 3*2^t := by have := offset_floor h; omega
  apply Nat.lt_of_mul_lt_mul_left (a := 2^t)
  linarith only [Nat.mul_le_mul_right y q,p.2]

theorem Near.suffix (p : Near (i+j) d y v) :
    Near j (oddSteps j (orbit shortcut i y)) (orbit shortcut i y) v := by
  obtain ⟨⟨e,rfl⟩,l⟩ := p
  rw [shortcut_orbit_add] at e
  refine ⟨⟨e,rfl⟩,?_⟩
  rw [pow_add 2,oddSteps_add,pow_add 3] at l
  apply Nat.lt_of_mul_lt_mul_left (a := 2^i)
  linarith only [l,Nat.mul_le_mul_left (3^oddSteps j (orbit shortcut i y))
    (shortcut_envelope i y).1]

theorem Near.high (p : Near t d y v) (l : i ≤ t) :
    v < 3*orbit shortcut i y+1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  exact p.suffix.start

/-- The ordinary map stays strictly above x throughout the given
number of steps, *excluding* the final state. -/
def AboveUntil (t y x : ℕ) := ∀ i < t, x < orbit step i y

theorem AboveUntil.next (h : x < y) (q : AboveUntil t (step y) x) :
    AboveUntil (t+1) y x := by
  intro i l
  cases i with
  | zero => exact h
  | succ i => exact q i (by omega)

theorem expand_above (h : ∀ i < t, x < orbit shortcut i y) :
    AboveUntil (t+oddSteps t y) y x := by
  induction t generalizing y with
  | zero => simp [AboveUntil,oddSteps]
  | succ t ih =>
    have a : x < y := h 0 (by omega)
    have b := ih (y := shortcut y) (fun i l => h (i+1) (by omega))
    by_cases even : y%2=0
    · rw [oddSteps,ite_eq_left even,add_zero,Nat.succ_add]
      apply AboveUntil.next a
      rwa [show step y=shortcut y by simp [step,shortcut,even]]
    rw [oddSteps,ite_eq_right even,Nat.succ_add,Nat.add_succ]
    apply AboveUntil.next a
    have e : (3*y+1)%2=0 := by omega
    apply AboveUntil.next (by simp [step,even]; omega)
    rwa [show step (step y)=shortcut y by simp [step,shortcut,even,e]]

/-- The path is measured in shortcut time t with odd count d.
The first visit to x is at ordinary time t+d. -/
def First (t d y x : ℕ) :=
  Path t d y x ∧ orbit step (t+d) y=x ∧ AboveUntil (t+d) y x

theorem down_to (px : 0 < x) (iL : i < L) : x < orbit shortcut i (2^L*x) := by
  obtain ⟨j,rfl⟩ : ∃ j, L = i+(j+1) := ⟨L-i-1,by omega⟩
  rw [pow_add,mul_assoc,(halves _ _).1]
  simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right
    (show 1 < 2^(j+1) by rw [pow_succ]; have := Nat.two_pow_pos j; omega) px

theorem Near.first (px : 0 < x) (l : 2 ≤ L) (p : Near t d y (2^L*x)) :
    First (t+L) d y x := by
  have q : Path (t+L) d y x := p.1.join (halves _ _)
  refine ⟨q,?_,?_⟩
  · rw [← q.2,Periods.expand,q.1]
  rw [← q.2]
  apply expand_above
  intro i h
  rcases le_total i t with r | r
  · have b := p.high r
    have a := Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide : 0 < 2) l)
    rw [show 2^2=4 by rfl] at a
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le r
  rw [shortcut_orbit_add,p.1.1]
  exact down_to px (by omega)


/-- Any no-smaller preimage at this odd depth keeps the small
offset, even if v is even. -/
theorem Near.replace (p : Near t d y v) (py : 0 < y)
    (e : orbit grow d z = orbit grow d y) (l : y ≤ z) : Near t d z v := by
  have eq := e.trans (image_of_path p.1)
  have small := p.2.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left _ l) _)
  refine ⟨?_,small⟩
  obtain ⟨r,h,a⟩ := path_of_small (py.trans_le l) (eq.symm ▸ small :
    orbit grow d z < 3^d*z + 2^t)
  have u : orbit shortcut r z = 2^(t-r)*v := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos r)
    rw [← restore,a,eq,← mul_assoc,← pow_add,Nat.add_sub_of_le h]
  have q : Path r d z (2^(t-r)*v) := ⟨u,a⟩
  simpa only [Nat.add_sub_of_le h,add_zero] using q.join (halves (t-r) v)

theorem Near.pad (p : Near t d y v) (k : ℕ) : Near (k+t) d (2^k*y) v := by
  refine ⟨p.1.pad k,?_⟩
  rw [pow_add,mul_assoc,mul_left_comm (3^d),← mul_add]
  exact Nat.mul_lt_mul_of_pos_left p.2 (Nat.two_pow_pos _)

end
end Fusion
end ConjectureLab.Collatz
