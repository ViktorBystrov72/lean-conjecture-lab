module

public import ConjectureLab.CollatzTritLayers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exactly which words allow arbitrarily late first arrivals
-/

@[expose] public section
namespace ConjectureLab.Collatz.LeadTrit

open Filter Finset Delays Rounding

noncomputable section

variable {x y t d s i k m n : ℕ}

open Census

/-- The observation at time n is included. -/
def Same (n x y : ℕ) : Prop :=
  ∀ i ≤ n, bit (orbit shortcut i x) = bit (orbit shortcut i y)

def Broad (n x : ℕ) : Prop := ∃ z ≥ 2^n, Same n x z

theorem broad_iff : Broad n x ↔ ∀ B : ℕ, ∃ z ≥ B, Same n x z := by
  refine ⟨?_,fun h => h (2^n)⟩
  rintro ⟨z,l,w⟩ B
  obtain ⟨y,v,h⟩ := plenty l B
  exact ⟨y,v.le,fun i hi => (w i hi).trans
    ((h y (mem_Icc.mpr ⟨le_rfl,by omega⟩)).1 i hi).symm⟩

theorem broad_short (p : 0 < x) (h : n ≤ 3 ∨ n = 4 ∧ ¬test x) : Broad n x := by
  apply broad_iff.mpr
  intro B
  obtain ⟨z,v,w⟩ := sharp p h B
  exact ⟨z,v.le,(w z (mem_Icc.mpr ⟨le_rfl,by omega⟩)).1⟩

theorem broad_five (p : 0 < x) : Broad 4 x ↔ ¬test x := by
  refine ⟨?_,fun h => broad_short p (.inr ⟨rfl,h⟩)⟩
  rintro ⟨z,l,w⟩ h
  have a : test z := ⟨(w 0 (by decide)).symm.trans h.1,(w 4 le_rfl).symm.trans h.2⟩
  have := (test_iff (by omega : 0 < z)).mp a
  omega

variable {M : ℕ}

theorem word_layers (h : Broad n x) (p : 0 < M) (R L : ℕ) :
    ∃ J, ∀ D ≥ J, ∃ S : Finset ℕ, (layer D).card ≤ 2^J*S.card ∧ Apart L S ∧
      ∀ y ∈ S, y ≡ R [MOD M] ∧ ∀ i ≤ L, Same n x (y+i) ∧ y+i ∈ layer D := by
  obtain ⟨z,l,w⟩ := h
  obtain ⟨J,f⟩ := proportion p R L z
  refine ⟨J,fun D u => ?_⟩
  obtain ⟨S,c,a,g⟩ := f D u
  refine ⟨S,c,a,fun y hy => ?_⟩
  obtain ⟨v,b,q⟩ := g y hy
  refine ⟨v,fun i hi => ⟨fun j hj => ?_,(q i hi).2⟩⟩
  exact (w j hj).trans (cylinder (q i hi).1
    ((Nat.pow_le_pow_right (by decide) hj).trans l)).symm

theorem word_clocks (h : Broad n x) (p : 0 < M) (R L : ℕ) :
    ∃ C : ℕ, ∀ m D : ℕ, C+9*m ≤ D →
      ∃ t d : ℕ, t+d = D ∧ ∃ S : Finset ℕ, 2^m ≤ S.card ∧ Apart L S ∧
        ∀ y ∈ S, y ≡ R [MOD M] ∧ ∀ i ≤ L, Same n x (y+i) ∧ Clock (y+i) t d := by
  obtain ⟨z,l,w⟩ := h
  obtain ⟨C,f⟩ := prescribed_clocks p R L z
  refine ⟨C,fun m D u => ?_⟩
  obtain ⟨t,d,b,e,S,c,a,g⟩ := f m D u
  refine ⟨t,d,e,S,c,a,fun y hy => ⟨(g y hy).1,fun i hi => ?_⟩⟩
  obtain ⟨q,v⟩ := (g y hy).2 i hi
  exact ⟨fun j hj => (w j hj).trans (cylinder q
    ((Nat.pow_le_pow_right (by decide) hj).trans l)).symm,v⟩

end
end ConjectureLab.Collatz.LeadTrit
