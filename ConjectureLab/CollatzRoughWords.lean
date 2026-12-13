module

public import ConjectureLab.CollatzPatchBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A ternary digit expansion using four powers of two

Allow the exponents 0, 1, 2, 3 to repeat in any order. At depth d
the resulting sums cover a whole interval except for multiples of
three. A later step places the digits in disjoint time intervals.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Progressions
open Finset

noncomputable section

open Positions Frontier Partners Savings

variable {x y d m a b z : ℕ}

inductive Rough : ℕ → ℕ → Prop where
  | nil : Rough 0 0
  | snoc {d x r : ℕ} (q : Rough d x) (h : r < 4) : Rough (d+1) (3*x+2^r)

def Inside (M x : ℕ) := M ≤ 2*x+1 ∧ x+2 ≤ 2*M ∧ ¬3 ∣ x

theorem step_rough (p : z%2=1) (h : Inside (3*(3*z)) x) :
    ∃ y r, Inside (3*z) y ∧ r < 4 ∧ x=3*y+2^r := by
  obtain ⟨i,rfl⟩ : ∃ i, z=2*i+1 := ⟨z/2,by omega⟩
  unfold Inside at *
  by_cases a : x%3=1
  · by_cases c : 3 ∣ x/3 ∨ 2*(3*(2*i+1)) < x/3+2
    · exact ⟨x/3-1,2,by omega,by decide,by norm_num; omega⟩
    · exact ⟨x/3,0,by omega,by decide,by norm_num; omega⟩
  · by_cases c : 3 ∣ x/3 ∨ 2*(3*(2*i+1)) < x/3+2
    · exact ⟨x/3-2,3,by omega,by decide,by norm_num; omega⟩
    · exact ⟨x/3,1,by omega,by decide,by norm_num; omega⟩

theorem rough (p : 0 < d) (h : Inside (3^d) x) : Rough d x := by
  induction d, p using Nat.le_induction generalizing x with
  | base =>
    change Inside 3 x at h
    unfold Inside at h
    rcases show x=1 ∨ x=2 ∨ x=4 by omega with rfl|rfl|rfl
    · exact Rough.nil.snoc (r := 0) (by decide)
    · exact Rough.nil.snoc (r := 1) (by decide)
    · exact Rough.nil.snoc (r := 2) (by decide)
  | succ n hn ih =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [pow_succ' 3 (i+1),pow_succ' 3 i] at h
    obtain ⟨y,r,f,b,rfl⟩ := step_rough (by rw [Nat.pow_mod]; simp) h
    rw [← pow_succ'] at f
    exact (ih f).snoc b

/-- Solve a linear congruence for an arbitrary positive modulus. -/
theorem solve (p : 0<m) (u : m.Coprime a) (b x : ℕ) :
    ∃ i < m, b+a*i ≡ x [MOD m] := by
  have h : (range m).image (fun i => (b+a*i)%m) = range m := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact mem_range.mpr (Nat.mod_lt _ p)
    apply le_of_eq
    symm
    apply card_image_iff.mpr
    intro i hi j hj e
    have q : b+a*i ≡ b+a*j [MOD m] := e
    exact (Nat.ModEq.cancel_left_of_coprime u
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl b) q)).eq_of_lt_of_lt
        (mem_range.mp hi) (mem_range.mp hj)
  have t := mem_range.mpr (Nat.mod_lt x p)
  rw [← h] at t
  obtain ⟨i,l,e⟩ := mem_image.mp t
  exact ⟨_,mem_range.mp l,e⟩

theorem rough_mod (p : 0 < m) (u : 3 ∣ m) (b : m ≤ 3^d) (v : ¬3 ∣ x) :
    ∃ y, Rough d y ∧ y ≡ x [MOD m] := by
  obtain ⟨i,l,e⟩ := solve (a := 1) p (by simp) (3^d/2) x
  rw [one_mul] at e
  have t := mt (e.dvd_iff u).mp v
  have q : 3 ≤ m := Nat.le_of_dvd p u
  have dpos : 0 < d := by by_contra! hd; rw [show d=0 by omega,pow_zero] at b; omega
  exact ⟨_,rough dpos (by unfold Inside; omega),e⟩

end
end Progressions
end ConjectureLab.Collatz
