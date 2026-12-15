module

public import ConjectureLab.CollatzTritLarge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A reduction to any realizable large word and any residue
-/

@[expose] public section
namespace ConjectureLab.Collatz.LeadTrit

open Filter Finset Delays Rounding

noncomputable section

variable {x y t d s i k m n : ℕ}

open Partners Census

variable {M : ℕ}

theorem counterexample_intervals (p : 0 < y) (m : ¬ReachesOne step y)
    (h : Broad n x) (q : 0 < M) (R L B : ℕ) :
    ∃ v > B, v ≡ R [MOD M] ∧
      ∀ i ≤ L, Same n x (v+i) ∧ ¬ReachesOne step (v+i) := by
  obtain ⟨k,w⟩ := odd_clock p 1
  have u := unit_target (show 0 < oddSteps k y by omega)
  obtain ⟨z,l,e⟩ := h
  obtain ⟨C,f⟩ := prescribed q R L z
  obtain ⟨t,d,b,_,S,c,_,g⟩ := f (B+1) (C+9*(B+1)) le_rfl _ u
  have a : ¬S ⊆ range (B+1) := by
    intro r
    have v := c.trans (card_le_card r)
    rw [card_range] at v
    exact Nat.lt_two_pow_self.not_ge v
  obtain ⟨v,r,w'⟩ := not_subset.mp a
  rw [mem_range] at w'
  refine ⟨v,by omega,(g v r).1,fun i hi => ?_⟩
  obtain ⟨s,j⟩ := (g v r).2 i hi
  exact ⟨fun a ha => (e a ha).trans (cylinder s
    ((Nat.pow_le_pow_right (by decide) ha).trans l)).symm,
    fun hit => m (reachesOne_of_shortcut_meeting j.1.symm hit)⟩

theorem reduction (h : Broad n x) (q : 0 < M) (R L : ℕ) :
    CollatzConjecture ↔ ∃ B : ℕ, ∀ v > B, v ≡ R [MOD M] →
      (∀ i ≤ L, Same n x (v+i)) → ∃ i ≤ L, ReachesOne step (v+i) := by
  constructor
  · exact fun f => ⟨0,fun v p _ _ => ⟨0,Nat.zero_le _,f _ p⟩⟩
  rintro ⟨B,f⟩ y p
  by_contra m
  obtain ⟨v,l,r,w⟩ := counterexample_intervals p m h q R L B
  obtain ⟨i,a,g⟩ := f v l r (fun i u => (w i u).1)
  exact (w i a).2 g

theorem word_iff_late (q : 0 < M) (R : ℕ) :
    Broad n x ↔ ∃ C : ℕ, ∀ D ≥ C, ∃ y, y ≡ R [MOD M] ∧ Same n x y ∧ Arrival y D := by
  classical
  constructor
  · intro w
    obtain ⟨C,f⟩ := word_clocks w q R 0
    refine ⟨C,fun D g => ?_⟩
    obtain ⟨t,d,e,S,c,_,u⟩ := f 0 D g
    obtain ⟨y,hy⟩ := card_pos.mp ((Nat.two_pow_pos 0).trans_le c)
    obtain ⟨a,b⟩ := (u y hy).2 0 le_rfl
    exact ⟨y,(u y hy).1,a,e ▸ b.first.2⟩
  rintro ⟨C,f⟩
  apply broad_iff.mpr
  intro B
  have e (i : ℕ) : ∃ y, y ≡ R [MOD M] ∧ Same n x y ∧ Arrival y (C+i) := f _ (by omega)
  choose z hz hw ha using e
  by_contra! h
  have g : Set.MapsTo z (↑(range (B+1))) (↑(range B)) :=
    fun i _ => mem_range.mpr (lt_of_not_ge fun l => h _ l (hw i))
  obtain ⟨i,_,j,_,v,u⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (by simp) g
  have a := ha i
  rw [u] at a
  have w := ha j
  rcases lt_or_gt_of_ne v with l|l
  · exact (w.2 (C+i) (by omega)).ne' a.1
  exact (a.2 (C+j) (by omega)).ne' w.1

end
end ConjectureLab.Collatz.LeadTrit
