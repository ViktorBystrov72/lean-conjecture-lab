module

public import ConjectureLab.CollatzSparseGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Breaks of a fixed lag in the parity sequence

A break is counted at the later of two unequal bits at distance q.
Cut just before the last break. The final part has period q, so it
is covered by at most two powers, or by just one when q is one.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Sparse

noncomputable section

open Filter Finset

variable {k d t x u y s h D B m n p N : ℕ}
variable {z H r w l q : ℕ} {a b : ℤ}
variable {K W g i j : ℕ}

open Bernstein

def breaks (q x t : ℕ) : Finset ℕ :=
  (range t).filter fun i => q ≤ i ∧ itinerary x (i-q) ≠ itinerary x i

theorem breaks_mem : i ∈ breaks q x t ↔
    i < t ∧ q ≤ i ∧ itinerary x (i-q) ≠ itinerary x i := by
  simp only [breaks,mem_filter,mem_range]

theorem suffix_repeats (le : s ≤ t) (h : ∀ i ∈ breaks q x t, i ≤ s) :
    Repeats q (orbit shortcut s x) (t-s) := by
  intro i lt
  rw [shift_bit,shift_bit]
  by_cases pos : q = 0
  · simp [pos]
  by_contra ne
  have m : s+(i+q) ∈ breaks q x t := breaks_mem.mpr
    ⟨by omega,by omega,by rw [show s+(i+q)-q=s+i by omega]; exact ne⟩
  have := h _ m
  omega

theorem before_break (m : s ∈ breaks q x t) :
    (breaks q x s).card < (breaks q x t).card := by
  apply card_lt_card
  have st := (breaks_mem.mp m).1
  constructor
  · intro i hi
    obtain ⟨l,e⟩ := breaks_mem.mp hi
    exact breaks_mem.mpr ⟨l.trans st,e⟩
  · intro sub
    exact (lt_irrefl s) (breaks_mem.mp (sub m)).1

theorem Repeats.cost (h : Repeats q x t) (pq : 0 < q) :
    ∃ k ≤ min 2 q, Blocks q k x t := by
  rcases eq_or_lt_of_le (show 1 ≤ q from pq) with eq|lt
  · subst q
    cases t with
    | zero => exact ⟨0,by decide,.nil _⟩
    | succ t =>
      exact ⟨1,by decide,Block.piece ⟨1,t+1,by decide,le_rfl,Nat.succ_pos _,by simp,
        h.power (by simp)⟩⟩
  rw [min_eq_left (show 2 ≤ q from lt)]
  exact h.pieces pq le_rfl

theorem breaks_cover (q x t : ℕ) (pq : 0 < q) :
    ∃ k ≤ min 2 q * ((breaks q x t).card+1), Blocks q k x t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases any : (breaks q x t).Nonempty
    · let s := (breaks q x t).max' any
      have mem : s ∈ breaks q x t := max'_mem _ any
      have st := (breaks_mem.mp mem).1
      have rep := suffix_repeats st.le (fun i m => le_max' _ i m)
      obtain ⟨a,l,u⟩ := ih s st
      obtain ⟨b,r,v⟩ := rep.cost pq
      have le := Nat.mul_le_mul_left (min 2 q) (before_break mem)
      refine ⟨a+b,?_,?_⟩
      · rw [Nat.mul_succ]
        exact Nat.add_le_add (l.trans le) r
      have e := u.join v
      rwa [Nat.add_sub_of_le st.le] at e
    have rep := suffix_repeats (Nat.zero_le t) (q:=q) (x:=x)
      (fun i m => False.elim (any ⟨i,m⟩))
    rw [Nat.sub_zero] at rep
    obtain ⟨k,le,e⟩ := rep.cost pq
    exact ⟨k,le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),e⟩

end
end Sparse
end ConjectureLab.Collatz
