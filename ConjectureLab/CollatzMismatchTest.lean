module

public import ConjectureLab.CollatzMismatchCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two finite tests and the remaining universal question
-/

@[expose] public section
namespace ConjectureLab.Collatz.Mismatch

open Filter Finset LeadTrit Real Periods RecordSteps
open Palindrome (rank residue ones)

noncomputable section

variable {x y t d s i j k m n p q u v r w : ℕ}

/-- A test at a single positive record. Exactly ceil(p/2) observations suffice. -/
def Test (x p : ℕ) := ∀ i < (p+1)/2, symbol x i ≠ 5 ∧ symbol x i < p

theorem test_sound (a : 0 < x) (h : Neighbor p u q v) (g : Test x p) :
    ¬ReachesOne step x ∧ ¬InjectiveOrbit x := by
  have e : shorter x p ((p+1)/2) = range ((p+1)/2) :=
    filter_true_of_mem (fun i l => (g i (mem_range.mp l)).2)
  have c := count_carry a h (n:=(p+1)/2) (by rw [e,card_range]; omega)
  exact (cycle_iff a).mpr ⟨_,c,fun i b => (g i b).1⟩

theorem test_iff (a : 0 < x) :
    ¬ReachesOne step x ∧ ¬InjectiveOrbit x ↔
      ∃ p u, Markers.Record p u ∧ 1 < p ∧ Test x p := by
  constructor
  · rintro ⟨c,l⟩
    obtain ⟨K,w⟩ := lengths_bounded a l
    obtain ⟨p,u,h,g⟩ := Markers.record_near (3^(K+1))
    have b := (g.deep le_rfl).trans (Markers.binary_longer h.gap)
    exact ⟨p,u,h,by omega,fun i _ => ⟨fun e => c ((hit_iff a).mpr ⟨i,e⟩),
      (w i).trans_lt (by omega)⟩⟩
  rintro ⟨_,_,h,l,g⟩
  obtain ⟨_,_,e⟩ := neighbor h l
  exact test_sound a e g

theorem classification (a : 0 < x) :
    (∃ i, symbol x i = 5) ∨
      (∃ p u, Markers.Record p u ∧ 1 < p ∧ Test x p) ∨
      Tendsto (symbol x) atTop atTop := by
  rw [← hit_iff a,← test_iff a,← escape_limit a]
  tauto

theorem reduction :
    CollatzConjecture ↔
      (∀ x, 0 < x → ∃ K, ∀ i, symbol x i ≤ K) ∧
      (∀ x p u, 0 < x → Markers.Record p u → 1 < p → ¬Test x p) := by
  constructor
  · intro h
    refine ⟨fun x a => lengths_bounded a (fun e => Joint.escapes_miss a e (h x a)),?_⟩
    exact fun x p u a g l c => ((test_iff a).mpr ⟨p,u,g,l,c⟩).1 (h x a)
  rintro ⟨g,c⟩ x a
  by_contra f
  obtain ⟨K,w⟩ := g x a
  have l : ¬InjectiveOrbit x := by
    intro e
    obtain ⟨i,b⟩ := (escape_lengths a).mp e K
    exact b.not_ge (w i)
  obtain ⟨p,u,h,b,v⟩ := (test_iff a).mp ⟨f,l⟩
  exact c x p u a h b v

end
end ConjectureLab.Collatz.Mismatch
