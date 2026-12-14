module

public import ConjectureLab.CollatzJointUnion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Charging a first visit against the same total as disjoint infinite paths
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Joint

noncomputable section

open Finset Filter Savings InverseMass Real ResidueBounds

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

open Delays Periods

variable {ι : Type*} {I : Finset ι} {X P : ι → ℕ}

theorem clock_tax (c : Clock x t d) :
    errorTerm t x ≤ (∑ y ∈ vertices x t, tax y) + 258/16382 + 2/8190 + log (251/200) := by
  have e : ∃ i, orbit shortcut i x < 16384 := ⟨t,by rw [c.path.1]; decide⟩
  let k := Nat.find e
  have low : orbit shortcut k x < 16384 := Nat.find_spec e
  have l : k ≤ t := Nat.find_min' e (by rw [c.path.1]; decide : orbit shortcut t x < 16384)
  have s : Set.InjOn (fun i => orbit shortcut i x) ↑(range k) :=
    c.simple.mono (fun _ h => range_mono l h)
  have a := path_error (fun i u => not_lt.mp (Nat.find_min e u)) s
  have w : orbit shortcut (t-k) (orbit shortcut k x) = 1 := by
    rw [← shortcut_orbit_add,Nat.add_sub_of_le l,c.path.1]
  have b := small_error (shortcut_positive c.pos k) low w (by
    intro i u
    rw [← shortcut_orbit_add]
    exact c.before (by omega))
  have z := add_le_add a b
  rw [← error_step,Nat.add_sub_of_le l] at z
  have sub : vertices x k ⊆ vertices x t := image_mono _ (range_mono l)
  have g := sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => tax_nonneg i)
  linarith only [g,z]

theorem clock_reaches (c : Clock x t d) (h : y ∈ vertices x t) :
    0 < y ∧ ReachesOne step y := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  refine ⟨shortcut_positive c.pos i,(reachesOne_iff_shortcut _).mpr ⟨t-i,?_⟩⟩
  rw [← shortcut_orbit_add,Nat.add_sub_of_le (mem_range.mp hi).le,c.path.1]

theorem Family.avoids (f : Family I X P) (m : 1 ∉ allVertices I X P)
    (h : y ∈ allVertices I X P) : ¬ReachesOne step y := by
  intro r
  obtain ⟨i,hi,e⟩ := mem_biUnion.mp h
  obtain ⟨n,u⟩ := (reachesOne_iff_shortcut y).mp r
  exact m (mem_biUnion.mpr ⟨i,hi,u ▸ (f.lap i hi).forward e n⟩)

theorem disjoint_clock (a : Separate S) (n : ℕ → ℕ) (f : Family I X P)
    (m : 1 ∉ allVertices I X P) (c : Clock x t d) :
    Disjoint (segments S n ∪ allVertices I X P) (vertices x t) := by
  apply disjoint_left.mpr
  intro y h g
  obtain ⟨p,r⟩ := clock_reaches c g
  rcases mem_union.mp h with w|w
  · exact escapes_miss p (a.free n w) r
  exact f.avoids m w r

theorem combined (a : Separate S) (T : ℕ → ℕ) (f : Family I X P)
    (m : 1 ∉ allVertices I X P) (c : Clock x t d) :
    (∑ y ∈ S, errorTerm (T y) y) + gap (∑ i ∈ I, P i) (totalOdd I X P) + errorTerm t x ≤
      38853/100000 + 258/16382 + 2/8190 + log (251/200) := by
  apply le_of_forall_pos_le_add
  intro ε h
  obtain ⟨n,l⟩ := a.paid T h
  have w := tax_sum (segments S n ∪ allVertices I X P ∪ vertices x t)
  rw [sum_union (disjoint_clock a n f m c),sum_union (a.disjoint f n)] at w
  linarith only [l,w,f.without_one m,clock_tax c]

theorem combined_strict (a : Separate S) (T : ℕ → ℕ) (f : Family I X P)
    (m : 1 ∉ allVertices I X P) (c : Clock x t d) :
    (∑ y ∈ S, errorTerm (T y) y) + gap (∑ i ∈ I, P i) (totalOdd I X P) + errorTerm t x <
      log 2 := by
  linarith only [combined a T f m c,log_gap]

end
end Joint
end ConjectureLab.Collatz
