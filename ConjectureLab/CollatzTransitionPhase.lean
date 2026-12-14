module

public import ConjectureLab.CollatzTallySection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Levels of the nine marked ternary prefixes

Index the nine marks by the corresponding even reference inputs.
Store the potential changes from the initial level and record
the exact balance at two marked endpoints of a path.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Transitions
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally

abbrev Slot := Fin 9

def word (i : Slot) : ℕ := words.get i

def phase (i : Slot) : ℕ := [40,33,36,49,72,65,48,34,17].get i

def index (i : Slot) : ℕ := [4,6,9,13,18,20,21,25,26].get i

variable {Y : ℕ → ℕ} {i j : Slot} {x a b t M : ℕ}

def Mark (x : ℕ) (i : Slot) (a : ℕ) := x / 3^a = word i

theorem visit_mark : Visit x ↔ ∃ i a, Mark x i a := by
  unfold Visit Mark word
  simp only [List.mem_iff_get]
  constructor
  · rintro ⟨a,i,e⟩
    exact ⟨i,a,e.symm⟩
  · rintro ⟨i,a,e⟩
    exact ⟨a,i,e.symm⟩

theorem Mark.visit (m : Mark x i a) : Visit x := visit_mark.mpr ⟨i,a,m⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem phase_table : ∀ i : Slot, index i < 27 ∧ ref (index i)%2=0 ∧
    word i = ref (index i)+1 ∧ phase i + index i*17 = 27 * weight ref (index i) := by
  decide +kernel

theorem Mark.value (m : Mark x i a) (hi : 297 ≤ x) :
    potential ref 27 x = potential ref 27 (ref 0) + phase i + 27*a + 1 := by
  obtain ⟨l,e,h,f⟩ := phase_table i
  unfold Mark at m
  rw [h] at m
  rw [code_level reference (high_ref hi) l e m]
  have := level reference l.le
  omega

theorem Mark.range (m : Mark x i a) :
    3^a*word i ≤ x ∧ x+1 ≤ 3^a*(word i+1) := by
  unfold Mark at m
  rw [← m]
  refine ⟨Nat.mul_div_le _ _,?_⟩
  rw [mul_comm]
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)

theorem between_marks (hi : ∀ k ≤ t, 297 ≤ Y k)
    (walk : ∀ k < t, Allowed (Y k) (Y (k+1))) (l : Mark (Y 0) i a) (r : Mark (Y t) j b) :
    27*(weight Y t+a)+phase i = 27*b+17*t+visits Y t+phase j := by
  have e := count reference.toLap (fun k lt => high_ref (hi k lt.le)) walk
  rw [visit_count,l.value (hi 0 (Nat.zero_le _)),r.value (hi t le_rfl)] at e
  omega

/-- The closed segment includes both marked endpoints. -/
structure Hop (M : ℕ) (Y : ℕ → ℕ) (t : ℕ) (i j : Slot) (a b : ℕ) : Prop where
  pos : 0 < t
  high : ∀ k ≤ t, M ≤ Y k
  walk : ∀ k < t, Allowed (Y k) (Y (k+1))
  first : Mark (Y 0) i a
  last : Mark (Y t) j b
  empty : ∀ k, 0 < k → k < t → ¬Visit (Y k)

theorem Hop.lower (h : Hop M Y t i j a b) {B : ℕ} (le : B ≤ M) : Hop B Y t i j a b :=
  {h with high := fun k l => le.trans (h.high k l)}

theorem Hop.once (h : Hop M Y t i j a b) : visits Y t = 1 := by
  classical
  unfold visits
  apply card_eq_one.mpr
  refine ⟨0,?_⟩
  ext k
  rw [mem_singleton,mem_filter,mem_range]
  constructor
  · rintro ⟨lt,m⟩
    exact Nat.eq_zero_of_not_pos (fun p => h.empty k p lt m)
  · rintro rfl
    exact ⟨h.pos,h.first.visit⟩

theorem Hop.short (h : Hop M Y t i j a b) (le : 8192 ≤ M) : t ≤ 38 := by
  by_contra! big
  obtain ⟨k,lt,v⟩ := cover_38 (Y := fun r => Y (r+1))
    (fun l hl => le.trans (h.high _ (by omega))) (fun l hl => h.walk _ (by omega))
  exact h.empty (k+1) (by omega) (by omega) v

end
end Transitions
end ConjectureLab.Collatz
