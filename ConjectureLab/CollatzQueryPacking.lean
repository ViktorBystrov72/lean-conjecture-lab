module

public import ConjectureLab.CollatzQueryMean

/-!
# Counting distinct successors of small block endpoints

The odd part of a ternary unit below 3^(b+1) belongs to one of
3^b triples. Each triple contains only one odd unit. Dividing out
a power of two preserves the next endpoint.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Blocks

open Finset

variable {x y n i j b : ℕ}

theorem odd_source (u : ¬3 ∣ y) :
    ∃ z ≤ y, z%2 = 1 ∧ ¬3 ∣ z ∧ nextValue z = nextValue y := by
  induction y using Nat.strong_induction_on with
  | ind y ih =>
    by_cases a : y%2 = 1
    · exact ⟨y,le_rfl,a,u,rfl⟩
    obtain ⟨z,l,o,v,e⟩ := ih (y/2) (by omega) (by omega)
    exact ⟨z,by omega,o,v,e.trans ((next_double (show 0 < y/2 by omega)).symm.trans
      (congrArg nextValue (by omega)))⟩

theorem small_source (u : ¬3 ∣ y) (h : y ≤ 3^(b+1)) :
    ∃ z, z/3 < 3^b ∧ z%2 = 1 ∧ ¬3 ∣ z ∧ nextValue z = nextValue y := by
  obtain ⟨z,l,o,v,e⟩ := odd_source u
  rw [pow_succ'] at h
  exact ⟨z,by omega,o,v,e⟩

def label (x i : ℕ) := digits (sample x (i+1))

theorem label_band (p : 0 < x) (i : ℕ) : Band (label x i) (sample x (i+1)) := by
  rw [label,sample_succ,← read (sample_pos p i)]
  exact band (sample_pos p i)

theorem one_stays (x : ℕ) (h : sample x i = 1) (l : i ≤ j) : sample x j = 1 := by
  induction j, l using Nat.le_induction with
  | base => exact h
  | succ j _ ih => rw [sample_succ,ih]; rfl

theorem label_pos (p : 0 < x) (a : sample x n ≠ 1) (l : i < n) : 0 < label x i := by
  have h := (label_band p i).2.1
  have z := sample_pos p (i+1)
  by_contra! e
  rw [Nat.eq_zero_of_le_zero e,pow_zero] at h
  exact a (one_stays x (show sample x (i+1) = 1 by omega) l)

def Separate (x n : ℕ) : Prop := Set.InjOn (fun i => sample x (i+2)) ↑(range n)

theorem small_labels (p : 0 < x) (s : Separate x n) (b : ℕ) :
    ((range n).filter fun i => label x i ≤ b+1).card ≤ 3^b := by
  classical
  let I := (range n).filter fun i => label x i ≤ b+1
  have h (i) (a : i ∈ I) :
      ∃ z, z/3 < 3^b ∧ z%2 = 1 ∧ ¬3 ∣ z ∧ nextValue z = sample x (i+2) := by
    have t := label_band p i
    rw [sample_succ x (i+1)]
    exact small_source t.2.2 (t.2.1.trans (Nat.pow_le_pow_right (by decide)
      (mem_filter.mp a).2))
  choose! f hf odd unit step using h
  change I.card ≤ 3^b
  conv_rhs => rw [← card_range (3^b)]
  apply card_le_card_of_injOn (fun i => f i/3)
  · intro i a
    exact mem_range.mpr (hf i a)
  intro i a j c e
  have l := odd i a
  have r := odd j c
  have u := unit i a
  have v := unit j c
  change f i/3 = f j/3 at e
  have w : f i = f j := by omega
  exact s (mem_filter.mp a).1 (mem_filter.mp c).1
    ((step i a).symm.trans ((congrArg nextValue w).trans (step j c)))

end ConjectureLab.Collatz.Blocks
