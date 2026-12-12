module

public import ConjectureLab.CollatzPrimitiveHeads
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import ConjectureLab.CollatzIntervals
public import ConjectureLab.CollatzBalance

/-!
# A counting estimate for arbitrary lists of distinct classes

One may use representatives from different components. The interval
bound for the two shortcut labels also gives an absolute summable
majorant after choosing one representative per class.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Savings
open Finset

noncomputable section

open Partners Frontier

open Periods.Intervals

variable {x : ℕ → ℕ} {s : Finset ℕ} {B D d : ℕ}

/-- The entries at distinct indices represent different classes. -/
def Separated (x : ℕ → ℕ) := ∀ ⦃i j⦄, Same (x i) (x j) → i = j

theorem Separated.inj (a : Separated x) : Function.Injective x := by
  intro i j e
  apply a
  rw [e]
  exact Same.refl _

theorem Separated.interval (a : Separated x) (pos : 0 < D)
    (inside : ∀ i ∈ s, B ≤ x i ∧ x i < B+D) :
    s.card^20 ≤ 12^20*D^19 := by
  let H := 11400*(D.log2+1)
  have time : Enough (D.log2+1) H := Or.inr le_rfl
  have fit : ∀ y ∈ s.image x, B ≤ y ∧ y < B+D := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact inside _ hi
  have sep : Set.InjOn (label H) ↑(s.image x) := by
    intro y hy z hz e
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    obtain ⟨h,k⟩ := Prod.mk.inj e
    have eq : Same (x i) (x j) := ⟨oddSteps H (x i),by rw [restore,k,restore,h]⟩
    rw [a eq]
  have q := power pos fit time
  rwa [card_image_of_injOn sep,card_image_of_injective _ a.inj] at q

private theorem short (l : d ≤ 13) : 8^d*32^(d+1) ≤ 64*243^d := by
  rw [pow_succ,← mul_assoc,← mul_pow]
  have r : 256^d ≤ 2*243^d := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 243^(13-d) by positivity)
    rw [mul_assoc 2,← pow_add,Nat.add_sub_of_le l]
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show 243 ≤ 256 by decide) (13-d))).trans
    rw [← pow_add,Nat.add_sub_of_le l]
    decide +kernel
  change 256^d*32 ≤ 64*243^d
  linarith only [r]

private theorem long (l : 14 ≤ d) :
    (8^d)^20*(12^20*(32^(d+1))^19) ≤ (64*243^d)^20 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  have a : (8^14)^20*(12^20*(32^15)^19) ≤ (64*243^14)^20 := by decide +kernel
  have b := Nat.pow_le_pow_left (show 8^20*32^19 ≤ 243^20 by decide +kernel) r
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm 20,mul_comm 19,
    pow_mul 8, pow_mul 32, pow_mul 243] at b
  rw [show 14+r+1=15+r by omega,pow_add 8,pow_add 32,pow_add 243,
    mul_pow,mul_pow (32^15),← mul_assoc 64,mul_pow (64*_)]
  simpa only [mul_comm,mul_assoc,mul_left_comm] using Nat.mul_le_mul a b

theorem Separated.sparse (a : Separated x) : SparseTrace x := by
  intro d s h
  by_cases l : d ≤ 13
  · have b : (s.image x).card ≤ 32^(d+1) := by
      rw [← card_range (32^(d+1))]
      apply card_le_card
      intro w hw
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
      exact mem_range.mpr (h i hi)
    rw [card_image_of_injective _ a.inj] at b
    exact (Nat.mul_le_mul_left _ b).trans (short l)
  have p := a.interval (show 0 < 32^(d+1) by positivity)
    (B := 0) (s := s) (fun i hi => ⟨Nat.zero_le _,by simpa using h i hi⟩)
  apply le_of_not_gt
  intro gt
  have q := Nat.pow_lt_pow_left gt (show 20 ≠ 0 by decide)
  rw [mul_pow (8^d)] at q
  exact q.not_ge ((Nat.mul_le_mul_left _ p).trans (long (by omega)))

theorem Separated.summable (a : Separated x) (pos : ∀ j, 0 < x j) :
    Summable (fun j => (1:ℝ) / (x j + (1:ℝ))) := by
  apply summable_of_sum_range_le (c := 1300) (fun _ => by positivity)
  intro t
  simpa using a.sparse.reciprocal_tail (d := 0) (range t) (fun j _ => pos j)

end
end Savings
end ConjectureLab.Collatz
