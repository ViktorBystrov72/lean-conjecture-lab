module

public import ConjectureLab.CollatzReturnBorders
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Exactly n plus one binary schedules

Each threshold at times zero through n gives a different prefix
profile. All are attained by ternary lists in the catalogue.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ReturnRotation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions Itinerary

variable {n i j : ℕ} {r s : ℝ} {a : Profile n}

theorem model_eq_iff (lr : 0 ≤ r) (hr : r < 1) (ls : 0 ≤ s) (hs : s < 1) :
    model n r = model n s ↔ ∀ j ≤ n, (border j ≤ r ↔ border j ≤ s) := by
  constructor
  · intro eq j l
    have h : ⌊j*angle+r⌋₊ = ⌊j*angle+s⌋₊ := congrFun eq ⟨j,Nat.lt_succ_of_le l⟩
    have p := threshold lr hr j
    rw [h,threshold ls hs] at p
    split at p <;> split at p <;> simp_all
    constructor <;> intro q <;> linarith
  · intro h
    funext j
    have p := threshold lr hr j.val
    simp only [h _ (Nat.le_of_lt_succ j.isLt)] at p
    rw [← threshold ls hs] at p
    have e := sub_left_inj.mp p
    exact Nat.cast_injective (R := ℝ) (add_right_cancel e)

theorem model_border (m : 0 ≤ r) (h : r < 1) (n : ℕ) :
    ∃ j ≤ n, model n r = model n (border j) := by
  let S := (range (n+1)).filter (fun i => border i ≤ r)
  have q : 0 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [border_zero]⟩
  obtain ⟨j,mj,best⟩ := exists_max_image S border ⟨0,q⟩
  obtain ⟨l,u⟩ := mem_filter.mp mj
  refine ⟨j,Nat.le_of_lt_succ (mem_range.mp l),
    (model_eq_iff m h (border_mem _).1 (border_mem _).2).mpr ?_⟩
  exact fun k b => ⟨fun p => best k (mem_filter.mpr ⟨mem_range.mpr (by omega),p⟩),
    fun p => p.trans u⟩

theorem model_distinct (n : ℕ) :
    Set.InjOn (fun j => model n (border j)) ↑(range (n+1)) := by
  intro i a j b h
  have eq := (model_eq_iff (border_mem _).1 (border_mem _).2
    (border_mem _).1 (border_mem _).2).mp h
  have l := (eq i (Nat.le_of_lt_succ (mem_range.mp a))).mp le_rfl
  have u := (eq j (Nat.le_of_lt_succ (mem_range.mp b))).mpr le_rfl
  exact border_injective (le_antisymm l u)

theorem binary_set (n : ℕ) :
    binary n = (range (n+1)).image (fun j => model n (border j)) := by
  ext a
  constructor
  · intro h
    obtain ⟨v,m,rfl⟩ := mem_image.mp h
    obtain ⟨_,x,u,rfl⟩ := mem_catalogue m
    obtain ⟨j,l,q⟩ := model_border (point_range u).1 (point_range u).2 n
    exact mem_image.mpr ⟨j,mem_range.mpr (by omega),((route_profile u n).trans q).symm⟩
  · intro h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    obtain ⟨x,u,r⟩ := rational_border j
    exact mem_image.mpr ⟨_,route_mem u,by rw [route_profile u,r]⟩

theorem binary_card (n : ℕ) : (binary n).card = n+1 := by
  rw [binary_set,card_image_of_injOn (model_distinct n),card_range]

theorem profile_model (h : a ∈ binary n) : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ a = model n r := by
  rw [binary_set] at h
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  exact ⟨_,(border_mem j).1,(border_mem j).2,rfl⟩


end
end ReturnRotation
end ConjectureLab.Collatz
