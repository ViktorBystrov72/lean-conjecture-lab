module

public import ConjectureLab.CollatzTritPrefix
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimal span of a finite leading-digit certificate
-/

@[expose] public section
namespace ConjectureLab.Collatz.LeadTrit

open Filter Finset Delays Rounding

noncomputable section

variable {x y t d s i k m n : ℕ}

def row (x : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (bit x, bit (orbit shortcut 1 x), bit (orbit shortcut 2 x),
    bit (orbit shortcut 3 x), bit (orbit shortcut 4 x))

theorem row_examples :
    row 16 = (0,1,0,1,0) ∧ row 18 = (1,0,0,1,0) ∧ row 24 = (1,0,1,0,0) ∧
    row 27 = (0,0,1,0,0) ∧ row 32 = (0,0,1,0,1) ∧ row 36 = (0,1,0,0,1) ∧
    row 2 = (1,0,1,0,1) ∧ row 8 = (1,0,1,0,1) := by
  simp only [row,Prod.mk.injEq]
  decide +kernel

theorem local_words (p : 0 < x) (h : ¬test x) :
    row x = row 16 ∨ row x = row 18 ∨ row x = row 24 ∨
    row x = row 27 ∨ row x = row 32 ∨ row x = row 36 := by
  let b := fun i => bit (orbit shortcut i x)
  have v (i : ℕ) : b i = 0 ∨ b i = 1 := bit_cases _
  have u (i : ℕ) : b i = 1 → b (i+1) = 0 := by
    intro e
    unfold b
    rw [shortcut_orbit_add]
    exact no_adjacent (shortcut_positive p i) e
  have w (i : ℕ) : b i = 0 → b (i+1) = 0 → b (i+2) = 1 := by
    intro a c
    unfold b at c ⊢
    rw [shortcut_orbit_add] at c ⊢
    exact no_triple (shortcut_positive p i) a c
  obtain ⟨e,f,g,j,k,l,_⟩ := row_examples
  rw [e,f,g,j,k,l]
  change (b 0,b 1,b 2,b 3,b 4) = _ ∨ (b 0,b 1,b 2,b 3,b 4) = _ ∨
    (b 0,b 1,b 2,b 3,b 4) = _ ∨ (b 0,b 1,b 2,b 3,b 4) = _ ∨
    (b 0,b 1,b 2,b 3,b 4) = _ ∨ (b 0,b 1,b 2,b 3,b 4) = _
  simp only [Prod.mk.injEq]
  change ¬(b 0 = 1 ∧ b 4 = 1) at h
  rcases v 0 with a|a
  · rcases v 1 with c|c
    · have d := w 0 a c
      have r := u 2 d
      rcases v 4 with z|z
      · exact .inr (.inr (.inr (.inl ⟨a,c,d,r,z⟩)))
      exact .inr (.inr (.inr (.inr (.inl ⟨a,c,d,r,z⟩))))
    have d := u 1 c
    rcases v 3 with r|r
    · exact .inr (.inr (.inr (.inr (.inr ⟨a,c,d,r,w 2 d r⟩))))
    exact .inl ⟨a,c,d,r,u 3 r⟩
  have c := u 0 a
  rcases v 2 with d|d
  · have r := w 1 c d
    exact .inr (.inl ⟨a,c,d,r,u 3 r⟩)
  have z : b 4 = 0 := (v 4).resolve_right (fun z => h ⟨a,z⟩)
  exact .inr (.inr (.inl ⟨a,c,d,u 2 d,z⟩))

theorem lift_five (p : 0 < x) (h : ¬test x) :
    ∃ y ≥ 16, ∀ i ≤ 4, bit (orbit shortcut i x) = bit (orbit shortcut i y) := by
  have a : ∃ y ≥ 16, row x = row y := by
    rcases local_words p h with v|v|v|v|v|v <;> exact ⟨_,by decide,v⟩
  obtain ⟨y,l,g⟩ := a
  simp only [row,Prod.mk.injEq] at g
  obtain ⟨g0,g1,g2,g3,g4⟩ := g
  refine ⟨y,l,?_⟩
  intro i r
  interval_cases i <;> assumption

theorem lift_four (p : 0 < x) :
    ∃ y ≥ 16, ∀ i ≤ 3, bit (orbit shortcut i x) = bit (orbit shortcut i y) := by
  by_cases h : test x
  · rcases (test_iff p).mp h with rfl|rfl <;> refine ⟨24,by decide,?_⟩ <;>
      intro i r <;> interval_cases i <;> decide +kernel
  obtain ⟨y,l,g⟩ := lift_five p h
  exact ⟨y,l,fun _ r => g _ (by omega)⟩

theorem sharp (p : 0 < x) (h : n ≤ 3 ∨ n = 4 ∧ ¬test x) (B : ℕ) :
    ∃ z > B, ∀ y ∈ Icc z (z+B),
      (∀ i ≤ n, bit (orbit shortcut i x) = bit (orbit shortcut i y)) ∧
      (∀ i ≤ B, 1 < orbit shortcut i y) := by
  have e : ∃ y ≥ 16, ∀ i ≤ n, bit (orbit shortcut i x) = bit (orbit shortcut i y) := by
    rcases h with l|⟨rfl,q⟩
    · obtain ⟨y,g,w⟩ := lift_four p
      exact ⟨y,g,fun _ u => w _ (u.trans l)⟩
    exact lift_five p q
  obtain ⟨v,l,a⟩ := e
  obtain ⟨z,u,b⟩ := plenty (n:=4) l B
  exact ⟨z,u,fun y g => ⟨fun i f => (a i f).trans ((b y g).1 i (by omega)).symm,(b y g).2⟩⟩

end
end ConjectureLab.Collatz.LeadTrit
