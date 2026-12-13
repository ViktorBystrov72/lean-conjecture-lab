module

public import ConjectureLab.CollatzSlopeLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Two ways to extend a target residue

There are two lifts of a residue in the doubled ternary interval.
Halving the even lift preserves depth. Taking the odd shortcut
on the other lift increases depth. Each map is injective.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace SlopeLaw
open Finset

noncomputable section

open InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

def splitLift (d b y : ℕ) := if y%2 = b then y else 3^d+y

def child (d b y : ℕ) := shortcut (splitLift d b y)

theorem lift_parity (d y : ℕ) (l : b ≤ 1) : splitLift d b y % 2 = b := by
  have a : 3^d % 2 = 1 := by rw [Nat.pow_mod]; simp
  unfold splitLift
  split <;> omega

theorem recover_lift (h : y < 3^d*2) :
    splitLift d (y%2) (y%3^d) = y := by
  have a : 3^d % 2 = 1 := by rw [Nat.pow_mod]; simp
  rcases lt_or_ge y (3^d) with lo | hi
  · simp [splitLift,Nat.mod_eq_of_lt lo]
  · rw [Nat.mod_eq_sub_mod hi,Nat.mod_eq_of_lt (by omega : y-3^d < 3^d)]
    unfold splitLift
    split <;> omega

theorem child_inj (l : b ≤ 1) :
    Set.InjOn (child d b) (units d : Set ℕ) := by
  intro x hx z hz e
  have u := (mem_range.mp (mem_filter.mp hx).1)
  have v := (mem_range.mp (mem_filter.mp hz).1)
  have px := lift_parity d x l
  have pz := lift_parity d z l
  have h : splitLift d b x = splitLift d b z := by
    simp only [child,shortcut,px,pz] at e
    split at e <;> omega
  unfold splitLift at h
  split_ifs at h <;> omega

theorem child_mem (a : y ∈ hits d t) (pos : 0 < d) (l : b ≤ 1) :
    child d b y ∈ hits (d+b) (t+1) := by
  rw [hit_image pos] at a
  obtain ⟨x,h,rfl⟩ := mem_image.mp a
  obtain ⟨u,c⟩ := mem_filter.mp h
  have low := mem_range.mp u
  have lift : ∃ z < 2^(t+1), oddSteps t z = d ∧
      orbit shortcut t z = splitLift d b (orbit shortcut t x) := by
    rw [pow_succ]
    unfold splitLift
    split
    · exact ⟨x,by omega,c,rfl⟩
    · refine ⟨2^t*1+x,by omega,?_,?_⟩
      · rwa [oddSteps_affine]
      · rw [orbit_shortcut_affine,c,mul_one]
  obtain ⟨z,low',e,p⟩ := lift
  rw [hit_image (by omega : 0 < d+b)]
  refine mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_range.mpr low',?_⟩,?_⟩
  · rw [oddSteps_add t 1,e,p]
    simp only [oddSteps,lift_parity d _ l,Nat.zero_add]
    split <;> omega
  · rw [shortcut_orbit_add t 1,p]
    rfl

theorem parent (h : x ∈ starts (d+1) (t+1)) (pos : 0 < d) :
    (∃ y ∈ hits (d+1) t, child (d+1) 0 y = orbit shortcut (t+1) x) ∨
    (∃ y ∈ hits d t, child d 1 y = orbit shortcut (t+1) x) := by
  obtain ⟨u,c⟩ := mem_filter.mp h
  have b := shortcut_block_lt (show x < 2^t*2 by simpa only [pow_succ] using mem_range.mp u)
  rw [oddSteps_add t 1] at c
  simp only [oddSteps,Nat.zero_add] at c
  have pp : 0 < oddSteps t x := by split at c <;> omega
  obtain ⟨o,p,_⟩ := shortcut_digit_split t x
  have a := ends pp (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),o⟩)
  rw [p] at a
  have e : child (oddSteps t x) (orbit shortcut t x%2)
      (orbit shortcut t x%3^oddSteps t x) = orbit shortcut (t+1) x := by
    rw [child,recover_lift b,shortcut_orbit_add t 1]
    rfl
  by_cases eq : orbit shortcut t x%2=0
  · rw [ite_eq_left eq,Nat.add_zero] at c
    rw [c] at a e
    rw [eq] at e
    exact .inl ⟨_,a,e⟩
  · rw [ite_eq_right eq,Nat.add_right_cancel_iff] at c
    rw [c] at a e
    rw [show orbit shortcut t x%2=1 by omega] at e
    exact .inr ⟨_,a,e⟩

end
end SlopeLaw
end ConjectureLab.Collatz
