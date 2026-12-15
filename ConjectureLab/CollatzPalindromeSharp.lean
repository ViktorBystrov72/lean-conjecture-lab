module

public import ConjectureLab.CollatzPalindromeWitness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exact observation horizon when a 46-place obstruction is known
-/

@[expose] public section
namespace ConjectureLab.Collatz.Palindrome

open Filter Finset LeadTrit Real LogTwoThree

noncomputable section

variable {x y t d s i j k m n q : ℕ}

open Delays

theorem equal_count (h : Same n x y) (l : t ≤ n+1) : count t x = count t y := by
  apply sum_congr rfl
  exact fun i g => h i (by have := mem_range.mp g; omega)

theorem transfer (a : Minimal q (orbit shortcut s x)) (h : Same n x y)
    (l : s+q ≤ n+1) : Minimal q (orbit shortcut s y) := by
  have v (t : ℕ) (b : t ≤ q) : ones t (orbit shortcut s x) = ones t (orbit shortcut s y) := by
    unfold ones
    congr 1
    apply sum_congr rfl
    intro i e
    rw [← shortcut_orbit_add,← shortcut_orbit_add]
    exact h _ (by have := mem_range.mp e; omega)
  exact minimal_iff.mpr ⟨a.record,by rw [← v q le_rfl,a.total],
    fun i u => (a.prefix u).trans (v i u.le)⟩

/-- n counts forward from the start of the occurrence, including position s+n. -/
def Predict (n : ℕ) : Prop :=
  ∀ x y s, 0 < x → 0 < y → Nat.log 3 x = Nat.log 3 y →
    Minimal 46 (orbit shortcut s x) → Same (s+n) x y →
    ∃ D, Arrival x D ∧ Arrival y D

theorem sufficient (l : 61 ≤ n) : Predict n := by
  intro x y s p u r a h
  have f := transfer a h (by omega)
  have g : read46 (orbit shortcut (s+46) x) = read46 (orbit shortcut (s+46) y) := by
    unfold read46
    simp only [← shortcut_orbit_add,h (s+46+4) (by omega),h (s+46+15) (by omega)]
  obtain ⟨D,w,e⟩ := forecast46 p a
  obtain ⟨E,b,c⟩ := forecast46 u f
  rw [g,r,equal_count h (by omega : s ≤ s+n+1)] at e
  exact ⟨D,w,by rwa [show D=E by omega]⟩

theorem predict_iff : Predict n ↔ 61 ≤ n := by
  refine ⟨fun h => ?_,sufficient⟩
  by_contra! v
  obtain ⟨r,a,_,m,_,f,g⟩ := neighbors
  obtain ⟨D,p,u⟩ := h 1455 1456 1 (by decide) (by decide) r m (fun i l => a i (by omega))
  rcases lt_or_ge D 140 with e|e
  · exact (f.2 D e).ne' p.1
  exact (u.2 96 (by omega)).ne' g.1

end
end ConjectureLab.Collatz.Palindrome
