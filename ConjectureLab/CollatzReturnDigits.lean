module

public import ConjectureLab.CollatzReturnObstruction
import Mathlib.Tactic.Linarith

/-!
# Height requirements from binary and ternary divisibility

Repeated inverse steps give two infinite families of constraints. No
size bound is needed on the exponent or on a least counterexample.
A separate test describes the last steps of a possible return to it.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

open Contacts

variable {m y x s k : ℕ}

/-- Removing pairs of excess divisions repeatedly gives a smaller odd
partner. The factor two in the premise preserves oddness of that partner. -/
theorem Verified.binary (v : Verified m) (f : ¬ReachesOne step y)
    (a : 2*4^s ∣ 3*y+1) : 4^s*(3*m+1) ≤ 3*y+1 := by
  induction s generalizing y with
  | zero =>
    have l : m ≤ y := by
      by_contra! h
      rw [pow_zero] at a
      exact f (v y (by omega) h)
    rw [pow_zero]
    omega
  | succ s ih =>
    obtain ⟨b,w⟩ := a
    rw [pow_succ] at w
    have t : 3*y+1 = 4*(2*4^s*b) := by rw [w]; ring
    have e : y%8 = 5 := by
      have h : 8 ∣ 3*y+1 := ⟨4^s*b,by rw [t]; ring⟩
      omega
    let z := y/4
    have o : z%2 = 1 := by unfold z; omega
    have h : y=4*z+1 := by unfold z; omega
    have r : orbit shortcut 3 y = orbit shortcut 1 z := by
      simp only [orbit,shortcut]
      split_ifs <;> omega
    have u := ih (y:=z) (fun g => f (reachesOne_of_shortcut_meeting r g)) ⟨b,by omega⟩
    rw [pow_succ]
    linarith only [h,u]

/-- An inverse odd run of length s starts at 2^s*(y+1)/3^s - 1. -/
theorem Verified.ternary (v : Verified m) (p : 0 < y) (f : ¬ReachesOne step y)
    (a : 3^s ∣ y+1) : 3^s*(m+1) ≤ 2^s*(y+1) := by
  induction s generalizing y with
  | zero =>
    have l : m ≤ y := le_of_not_gt fun h => f (v y p h)
    simp only [pow_zero,one_mul]
    omega
  | succ s ih =>
    obtain ⟨b,w⟩ := a
    rw [pow_succ',Nat.mul_assoc] at w
    let z := (2*y-1)/3
    have h : 3*(z+1) = 2*(y+1) := by unfold z; omega
    have r : orbit shortcut 0 y = orbit shortcut 1 z := by
      simp only [orbit,shortcut]
      split <;> omega
    have u := ih (y:=z) (by omega) (fun g => f (reachesOne_of_shortcut_meeting r g))
      ⟨2*b,by rw [mul_left_comm]; omega⟩
    rw [pow_succ',pow_succ',Nat.mul_assoc]
    linarith only [u,congrArg (fun n => 2^s*n) h]

theorem least_digits (f : LeastMiss x) (i : ℕ) :
    let y := orbit step i x
    ∀ s, (2*4^s ∣ 3*y+1 → 4^s*(3*x+1) ≤ 3*y+1) ∧
      (3^s ∣ y+1 → 3^s*(x+1) ≤ 2^s*(y+1)) := by
  obtain ⟨p,a⟩ := later f.pos f.miss i
  exact fun _ => ⟨(least_verified f).binary a,(least_verified f).ternary p a⟩

/-- A visit to a multiple of three can only follow a run of halvings. -/
theorem only_doubles (a : 3 ∣ x) (e : orbit step k y = x) : y = 2^k*x := by
  induction k generalizing y with
  | zero => simpa [orbit] using e
  | succ k ih =>
    have u := ih (y:=step y) e
    have z : 3 ∣ 2^k*x := dvd_mul_of_dvd_right a _
    rw [pow_succ',Nat.mul_assoc]
    rw [step] at u
    split at u <;> omega

/-- The least miss need not itself be periodic. If it is, it is 1 or 7
modulo nine. The latter case forces four final consecutive halvings. -/
theorem least_lap (f : LeastMiss x) (p : 0 < k) (e : orbit step k x = x) :
    (x%9 = 1 ∨ x%9 = 7) ∧ 4 ≤ k ∧
    orbit step (k-1) x = 2*x ∧ orbit step (k-2) x = 4*x ∧
    (x%9 = 7 → orbit step (k-3) x = 8*x ∧ orbit step (k-4) x = 16*x) := by
  obtain ⟨b,u,r,_⟩ := least_profile f
  have l := f.large
  have no (i : ℕ) : ¬3 ∣ orbit step i x := by
    intro a
    have g : orbit step (i+k) x = orbit step i x := by rw [Nat.add_comm,travel,e]
    rw [travel] at g
    have z := only_doubles a g
    have t : 1 < (2:ℕ)^k := Nat.one_lt_pow (by omega) (by decide)
    have pos := (later f.pos f.miss i).1
    have w := Nat.mul_lt_mul_of_pos_right t pos
    rw [one_mul] at w
    exact w.ne z
  have tri : ¬3 ∣ x := no 0
  have q : x%9 = 1 ∨ x%9 = 7 := by omega
  have big : 4 ≤ k := by
    by_contra! a
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with h|h|h <;>
      rw [h] at e <;> simp only [orbit,step] at e <;> split_ifs at e <;> omega
  have edge (i : ℕ) (s : i < k) : step (orbit step (k-(i+1)) x) = orbit step (k-i) x := by
    change orbit step 1 (orbit step (k-(i+1)) x) = _
    rw [← travel,show k-(i+1)+1=k-i by omega]
  have h₁ : orbit step (k-1) x = 2*x := by
    have z := edge 0 p
    simp only [Nat.sub_zero,zero_add,e,step] at z
    split at z <;> omega
  have h₂ : orbit step (k-2) x = 4*x := by
    have z : step (orbit step (k-2) x) = orbit step (k-1) x := edge 1 (by omega)
    rw [h₁,step] at z
    split at z <;> omega
  refine ⟨q,big,h₁,h₂,?_⟩
  intro m
  have h₃ : orbit step (k-3) x = 8*x := by
    have z : step (orbit step (k-3) x) = orbit step (k-2) x := edge 2 (by omega)
    have := no (k-3)
    rw [h₂,step] at z
    split at z <;> omega
  have z : step (orbit step (k-4) x) = orbit step (k-3) x := edge 3 (by omega)
  rw [h₃,step] at z
  exact ⟨h₃,by split at z <;> omega⟩

end ConjectureLab.Collatz.Returns
