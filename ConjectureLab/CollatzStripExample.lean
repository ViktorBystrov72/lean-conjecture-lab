module

public import ConjectureLab.CollatzStripShort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# All short copies on the positive integers

Every proper ternary copy at displacement at most 46 occurs at
displacement 27 in the ten-element tree at 47. One path from 27
contains five copies before the failure at 71.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace PrefixForest
open Finset

noncomputable section

open Choices Partners Savings Frontier Markers Separation Tally

variable {p u x y z k a b r s t : ℕ}

def eligible (p z E : ℕ) (c : Code) : Prop :=
  c.e ≤ 1 ∧ 2*c.e ≤ c.a ∧ 2^c.a*E < 2^p ∧ 3^c.count ∣ 2^c.a*z+1

instance decide_eligible (p z E : ℕ) (c : Code) : Decidable (eligible p z E c) := by
  unfold eligible
  infer_instance

theorem table_eq (p u z : ℕ) :
    codes p u z = (pool z p (p-u)).filter (eligible p z (excess p u z)) := by
  ext c
  rw [codes,mem_filter,mem_filter]
  rfl

theorem excess_47 : excess 27 17 47 = 2^24 := by
  rw [excess,image_of_path return_27.segment]
  decide

def ten : Finset ℕ := {27,31,41,47,55,62,83,94,125,188}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem tree_47 : tree 27 17 47 = ten := by
  rw [tree,table_eq,excess_47]
  decide +kernel

theorem short_strip (lim : p ≤ 46) :
    Strip p u x ↔ p=27 ∧ u=17 ∧ x ∈ ten := by
  constructor
  · intro h
    obtain ⟨z,⟨g,a⟩,_⟩ := h.forest
    obtain ⟨rfl,rfl,rfl⟩ := short_exit g lim
    exact ⟨rfl,rfl,tree_47 ▸ a⟩
  · rintro ⟨rfl,rfl,m⟩
    rw [← tree_47] at m
    obtain ⟨_,f⟩ := (tree_iff (strict_sink return_27).member).mp m
    exact f.first

theorem short_copies (px : 0<x) (lim : p ≤ 46) :
    Prefix p x ↔ p=27 ∧ x ∈ ten := by
  constructor
  · intro h
    obtain ⟨u,g,_⟩ := (prefix_iff px).mp h
    obtain ⟨a,_,b⟩ := (short_strip lim).mp g
    exact ⟨a,b⟩
  · rintro ⟨rfl,m⟩
    exact ((short_strip lim (u:=17)).mpr ⟨rfl,rfl,m⟩).ternary

theorem five_copies : Copies 27 27 4 ∧ ¬Prefix 27 (path 27 5) := by
  have v : (Code.mk 2 2 1).Valid 27 17 47 := by
    rw [Code.Valid,excess_47]
    decide
  have m := (v.trace (x:=27) (by unfold Code.At; decide) (strict_sink return_27).member).1
  exact ⟨m.copies,(show path 27 5 = shortcut 47 by decide +kernel).symm ▸
    (strict_sink return_27).no_copy⟩

end
end PrefixForest
end ConjectureLab.Collatz
