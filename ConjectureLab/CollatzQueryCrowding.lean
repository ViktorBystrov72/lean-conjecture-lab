module

public import ConjectureLab.CollatzQueryMisses
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A relative count forced by a nonterminating input

Use the same cutoff for both counts. The factor 229 can be obtained
by comparing growth under dilation by 228 with linear growth. There
is no assertion of positive density among all integers.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

open Finset Partners Delays

variable {x X n : ℕ}

theorem misses_le (X : ℕ) : (misses X).card ≤ X := by
  classical
  have e : (Icc 1 X).card = X := by simp
  exact (card_le_card (filter_subset _ _)).trans_eq e

theorem faster (n : ℕ) : (228+n)*228^n ≤ 228*229^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ (228+n)*228^n*229 := by
        rw [pow_succ]
        have h : 0 ≤ n*228^n := Nat.zero_le _
        nlinarith only [h]
      _ ≤ 228*229^n*229 := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ,mul_assoc]

theorem crowding (p : 0 < (misses X).card) :
    ∃ j ≤ 228*X, (misses (228^j*X)).card < 229*(twins (228^j*X)).card := by
  by_contra! h
  have bound (n : ℕ) (v : n ≤ 228*X) : 229^n ≤ (misses (228^n*X)).card := by
    induction n with
    | zero => simpa using p
    | succ n ih =>
      have b := (ih (by omega)).trans (twins_lower (228^n*X))
      rw [← mul_assoc,← pow_succ'] at b
      rw [pow_succ']
      exact (Nat.mul_le_mul_left _ b).trans (h _ v)
  let n := 228*X
  have l : 229^n ≤ 228^n*X := (bound _ le_rfl).trans (misses_le _)
  have a := (faster n).trans (Nat.mul_le_mul_left 228 l)
  rw [show 228*(228^n*X) = n*228^n by unfold n; ring] at a
  exact (Nat.not_succ_le_self n)
    ((show n+1 ≤ 228+n by omega).trans (Nat.le_of_mul_le_mul_right a (by positivity)))

theorem twins_iff : CollatzConjecture ↔
    ∃ B, ∀ X ≥ B, 229*(twins X).card ≤ (misses X).card := by
  constructor
  · intro h
    refine ⟨0,fun X _ => ?_⟩
    have e : misses X = ∅ := eq_empty_of_forall_notMem (by
      intro x hx
      obtain ⟨p,_,m⟩ := mem_misses.mp hx
      exact m (h x p))
    simp [twins,e]
  rintro ⟨B,h⟩ x p
  by_contra m
  have u : x ∈ misses (B+x) := mem_misses.mpr ⟨p,by omega,m⟩
  obtain ⟨j,_,l⟩ := crowding (card_pos.mpr ⟨x,u⟩)
  exact l.not_ge (h _ ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (by positivity))))

end ConjectureLab.Collatz.Census
