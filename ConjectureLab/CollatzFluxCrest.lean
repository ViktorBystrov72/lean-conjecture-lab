module

public import ConjectureLab.CollatzFluxFirstExit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A finite formula for the maximum on an infinite tail

At the first vertex above B a path either starts there or
leaves the box by one odd edge. Only B+1 and the destinations
of these edges need be tested, with paths confined up to exit.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Flux

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

open Midpoints

variable {H : ℕ} {A : Finset ℕ}

open Peaks

variable {F G : ℕ → ℝ} {α β : ℝ}

variable {C : Finset ℕ}

def candidates (B : ℕ) := insert (B+1) (exits B)

theorem next_mem (B : ℕ) : B+1 ∈ candidates B := mem_insert_self _ _

theorem candidates_high (h : y ∈ candidates B) : B < y := by
  rcases mem_insert.mp h with rfl|a
  · exact Nat.lt_succ_self _
  exact exit_range a

def crest (B : ℕ) := (candidates B).sup' ⟨_,next_mem B⟩ (update (boxed B))

theorem crest_at (h : y ∈ candidates B) : update (boxed B) y ≤ crest B :=
  le_sup' (update (boxed B)) h

theorem crest_pos (B : ℕ) : 0 < crest B :=
  ((supply_pos (Nat.succ_pos B)).trans_le (update_supply _ _)).trans_le (crest_at (next_mem B))

theorem outside_le (h : B < y) : update (boxed B) y ≤ crest B := by
  by_cases a : y ∈ exits B
  · exact crest_at (mem_insert_of_mem a)
  rw [no_exit h a]
  exact ((supply_anti (Nat.succ_pos B) h).trans (update_supply _ _)).trans (crest_at (next_mem B))

theorem path_le_crest (p : 0 < z) (h : B < orbit shortcut t z) : carried t z ≤ crest B := by
  obtain ⟨i,l,w⟩ := cross_by p h
  exact (((carried_strict p).antitone l).trans w.bound).trans (outside_le w.high)

theorem tail_le (h : B < y) : full y ≤ crest B := by
  have p := Nat.zero_lt_of_lt h
  rw [full_origin p]
  exact path_le_crest (root_pos p) (by rwa [read p])

theorem crest_spec (B : ℕ) :
    ∃ y ∈ candidates B, update (boxed B) y = crest B ∧ full y = crest B := by
  obtain ⟨y,h,a⟩ := exists_max_image (candidates B) (update (boxed B)) ⟨_,next_mem B⟩
  have g : crest B ≤ update (boxed B) y := sup'_le _ _ a
  exact ⟨y,h,(crest_at h).antisymm g,(tail_le (candidates_high h)).antisymm
    (g.trans (boxed_upper _ _))⟩

theorem exact_tail (B : ℕ) : IsGreatest {r | ∃ y > B, full y = r} (crest B) := by
  obtain ⟨y,h,_,v⟩ := crest_spec B
  refine ⟨⟨y,candidates_high h,v⟩,?_⟩
  rintro r ⟨z,a,rfl⟩
  exact tail_le a

theorem crest_anti : Antitone crest := by
  intro B N l
  obtain ⟨y,h,_,v⟩ := crest_spec N
  exact v.symm.trans_le (tail_le (l.trans_lt (candidates_high h)))

theorem crest_le_optimum (B : ℕ) : crest B ≤ optimum B := by
  obtain ⟨y,h,e,_⟩ := crest_spec B
  rw [← e,← deficit_outside (candidates_high h)]
  exact (deficit_sum (profile_nonneg _) (profile_sum _)).le_tsum y
    (fun _ _ => deficit_nonneg _ _)

end
end Flux
end ConjectureLab.Collatz
