module

public import ConjectureLab.CollatzFluxCrest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Every global maximizer is visible at the first crossing

No path realizing the maximum on an infinite tail can have
visited the tail earlier. At each maximizing endpoint, the
finite calculation recovers every maximizing source and time.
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

theorem tail_first (p : 0 < z) (h : B < orbit shortcut t z) (a : carried t z = crest B) :
    Crossing B z t := by
  refine ⟨p,h,fun i l => ?_⟩
  by_contra! b
  have m := (carried_strict p l).trans_le (path_le_crest p b)
  exact m.ne a

theorem tail_peak (h : B < y) (a : full y = crest B) (p : Peak Set.univ y z t) :
    Crossing B z t := by
  have py := Nat.zero_lt_of_lt h
  exact tail_first (B := B) (source_pos py p.hit) (by rwa [p.hit])
    ((full_eq py p).symm.trans a)

theorem seen (h : B < y) (a : full y = crest B) :
    update (boxed B) y = crest B := by
  have py := Nat.zero_lt_of_lt h
  have q := (tail_peak h a (chosen py).toPeak).bound
  rw [read py,← full_origin py,a] at q
  exact (outside_le h).antisymm q

theorem all_maximizers (h : B < y) :
    full y = crest B ↔ y ∈ candidates B ∧ update (boxed B) y = crest B := by
  constructor
  · intro a
    have s := seen h a
    refine ⟨?_,s⟩
    by_cases e : y ∈ exits B
    · exact mem_insert_of_mem e
    rw [no_exit h e] at s
    rcases eq_or_lt_of_le (show B+1 ≤ y from h) with m|m
    · exact m ▸ next_mem B
    have g : supply y < supply (B+1) := by
      apply one_div_lt_one_div_of_lt (by positivity : (0:ℝ) < ((B+1:ℕ):ℝ)*((B+1:ℕ)+1:ℝ))
      have k : ((B+1:ℕ):ℝ) < y := by exact_mod_cast m
      gcongr
    exact (g.not_ge (((update_supply _ _).trans (crest_at (next_mem B))).trans_eq s.symm)).elim
  rintro ⟨_,e⟩
  exact (tail_le h).antisymm (e.symm.trans_le (boxed_upper _ _))

theorem first_drop (B : ℕ) :
    crest B = max (full (B+1)) (crest (B+1)) := by
  refine le_antisymm ?_ (max_le (tail_le (Nat.lt_succ_self _)) (crest_anti (Nat.le_succ _)))
  obtain ⟨y,h,e⟩ := (exact_tail B).1
  rcases eq_or_lt_of_le (show B+1 ≤ y from h) with r|r
  · exact le_max_of_le_left (by rw [r,e])
  exact le_max_of_le_right (e.symm.trans_le (tail_le r))

end
end Flux
end ConjectureLab.Collatz
