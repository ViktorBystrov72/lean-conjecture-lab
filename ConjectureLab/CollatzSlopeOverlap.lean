module

public import ConjectureLab.CollatzSlopeChildren
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The exact overlap in one shortcut extension

The even and odd images meet at the child of z exactly when
both z and 3z+1 have arrived at their respective depths. This costs
the maximum of their two minimum times.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace SlopeLaw
open Finset

noncomputable section

open InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

theorem hit_succ (pos : 0 < d) (t : ℕ) :
    hits (d+1) (t+1) = (hits (d+1) t).image (child (d+1) 0) ∪
      (hits d t).image (child d 1) := by
  ext y
  rw [mem_union,mem_image,mem_image]
  constructor
  · intro a
    rw [hit_image (Nat.succ_pos _)] at a
    obtain ⟨_,h,rfl⟩ := mem_image.mp a
    exact parent h pos
  rintro (⟨z,h,rfl⟩ | ⟨z,h,rfl⟩)
  · exact child_mem h (Nat.succ_pos _) (Nat.zero_le 1)
  · exact child_mem h pos le_rfl

theorem fork_pair (d z : ℕ) :
    child d 1 z = child (d+1) 0 (3*z+1) := by
  have a : 3^d % 2 = 1 := by rw [Nat.pow_mod]; simp
  unfold child splitLift shortcut
  rw [pow_succ]
  split_ifs <;> omega

theorem fork_unit (h : z ∈ units d) : 3*z+1 ∈ units (d+1) := by
  have := mem_range.mp (mem_filter.mp h).1
  exact mem_filter.mpr ⟨mem_range.mpr (by rw [pow_succ]; omega),by omega⟩

theorem child_on (b : ℕ) (l : b ≤ 1) (d t : ℕ) :
    Set.InjOn (child d b) (hits d t : Set ℕ) :=
  (child_inj l).mono fun _ a => (mem_filter.mp a).1

def joint (d z : ℕ) := max (cost d z) (cost (d+1) (3*z+1))

open Classical in
def overlap (d t : ℕ) := (units d).filter fun z => joint d z ≤ t

theorem overlaps (d t : ℕ) :
    (hits (d+1) t).image (child (d+1) 0) ∩ (hits d t).image (child d 1) =
      (overlap d t).image (child d 1) := by
  classical
  ext y
  simp only [mem_inter,mem_image]
  constructor
  · rintro ⟨⟨x,h,e⟩,⟨z,a,rfl⟩⟩
    obtain ⟨u,p⟩ := mem_filter.mp a
    rw [fork_pair] at e
    have g := child_inj (Nat.zero_le 1) (mem_filter.mp h).1 (fork_unit u) e
    subst x
    exact ⟨z,mem_filter.mpr ⟨u,max_le p (mem_filter.mp h).2⟩,rfl⟩
  · rintro ⟨z,h,rfl⟩
    obtain ⟨u,b⟩ := mem_filter.mp h
    obtain ⟨p,q⟩ := max_le_iff.mp b
    exact ⟨⟨_,mem_filter.mpr ⟨fork_unit u,q⟩,(fork_pair d z).symm⟩,
      ⟨_,mem_filter.mpr ⟨u,p⟩,rfl⟩⟩

theorem recurrence (pos : 0 < d) (t : ℕ) :
    (hits (d+1) (t+1)).card + (overlap d t).card = (hits (d+1) t).card + (hits d t).card := by
  have ij : Set.InjOn (child d 1) (overlap d t : Set ℕ) :=
    (child_inj le_rfl).mono fun _ a => (mem_filter.mp a).1
  rw [hit_succ pos,← card_image_of_injOn ij,← overlaps,card_union_add_card_inter,
    card_image_of_injOn (child_on 0 (by decide) _ _),
    card_image_of_injOn (child_on 1 le_rfl _ _)]

end
end SlopeLaw
end ConjectureLab.Collatz
