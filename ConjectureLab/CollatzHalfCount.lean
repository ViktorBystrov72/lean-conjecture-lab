module

public import ConjectureLab.CollatzHalfPairs

/-!
# Counting half-turn mismatches

A mismatch is a difference of exponents at distance n in the odd
word of length 2n. Its indicator has period n. Cutting immediately
after a mismatch makes the last digit in a half-lap a mismatch.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Half

open Finset

variable {Y T : ℕ → ℕ} {n F i j a b : ℕ}

/-- The offsets of unequal exponents in m comparisons, starting at i. -/
def changes (T : ℕ → ℕ) (n i m : ℕ) : Finset ℕ :=
  (range m).filter fun k => digit T (i+k) ≠ digit T (i+k+n)

theorem mem_changes : j ∈ changes T n i a ↔
    j < a ∧ digit T (i+j) ≠ digit T (i+n+j) := by
  simp only [changes,mem_filter,mem_range,show i+j+n = i+n+j by omega]

theorem changes_add (T : ℕ → ℕ) (n i a b : ℕ) :
    (changes T n i (a+b)).card = (changes T n i a).card + (changes T n (i+a) b).card := by
  simp only [changes,card_filter,sum_range_add,Nat.add_assoc]

private theorem all_other {S : Finset ℕ} {p q t : ℕ}
    (few : S.card < 3) (hp : p ∈ S) (hq : q ∈ S) (ne : p ≠ q)
    (tp : t ≠ p) (tq : t ≠ q) : t ∉ S := by
  intro ht
  have sub : ({t,p,q} : Finset ℕ) ⊆ S := by
    intro r hr
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl
    · exact ht
    · exact hp
    exact hq
  have h := card_le_card sub
  simp [tp,tq,ne] at h
  omega

variable (c : Circuit Y T n F)
include c

theorem Circuit.digit_period (i : ℕ) : digit T (i+n+n) = digit T i := c.clock_period i 1

theorem Circuit.changes_period (i m : ℕ) : changes T n (i+n) m = changes T n i m := by
  ext j
  rw [mem_changes,mem_changes,show i+n+n+j = i+j+n+n by omega,c.digit_period,ne_comm]

theorem Circuit.half_card (i k : ℕ) :
    (changes T n (i+k) n).card = (changes T n i n).card := by
  have u := changes_add T n i k n
  rw [Nat.add_comm k n,changes_add,c.changes_period] at u
  omega

theorem Circuit.some_change (i : ℕ) : ∃ j < n, digit T (i+j) ≠ digit T (i+j+n) := by
  by_contra! h
  have e (m : ℕ) (l : m ≤ n) : clock T i m = clock T (i+n) m := by
    induction m with
    | zero => rw [clock_zero,clock_zero]
    | succ m ih =>
      rw [clock_step c.toRun,clock_step c.toRun,ih (by omega),h m l,
        show i+m+n = i+n+m by omega]
  have p := c.half_sum i
  rw [e n le_rfl] at p
  omega

/-- After a cut, one or two mismatches in the next n positions would
give just one or two pairs of opposite blocks. -/
theorem Circuit.three_after_cut (last : digit T (i+(n-1)) ≠ digit T (i+n+(n-1))) :
    3 ≤ (changes T n i n).card := by
  have pos : 0 < n := by have := c.length; omega
  by_contra! few
  by_cases early : ∃ j, j+1 < n ∧ digit T (i+j) ≠ digit T (i+n+j)
  · obtain ⟨j,l,d⟩ := early
    have e (t : ℕ) (ht : t+1 < n) (hj : t ≠ j) :
        digit T (i+t) = digit T (i+n+t) := by
      by_contra ne
      exact all_other few (mem_changes.mpr ⟨by omega,last⟩) (mem_changes.mpr ⟨by omega,d⟩)
        (by omega) (by omega) hj (mem_changes.mpr ⟨by omega,ne⟩)
    have one : Block T i (i+n) (j+1) := Block.of_digits c.toRun (by omega)
      (fun t h => e t (by omega) (by omega)) d
    have two : Block T (i+(j+1)) (i+n+(j+1)) (n-(j+1)) := by
      apply Block.of_digits c.toRun (by omega)
      · intro t h
        rw [Nat.add_assoc i (j+1),Nat.add_assoc (i+n) (j+1)]
        exact e _ (by omega) (by omega)
      rw [show i+(j+1)+(n-(j+1)-1) = i+(n-1) by omega,
        show i+n+(j+1)+(n-(j+1)-1) = i+n+(n-1) by omega]
      exact last
    exact c.no_pairs (i:=i) (a:=j+1) (b:=n-(j+1)) ⟨by omega,one,two⟩
  push Not at early
  exact c.no_single i (Block.of_digits c.toRun pos early last)

theorem Circuit.three (i : ℕ) : 3 ≤ (changes T n i n).card := by
  obtain ⟨j,_,d⟩ := c.some_change i
  have pos : 0 < n := by have := c.length; omega
  rw [← c.half_card i (j+1)]
  apply c.three_after_cut
  rw [show i+(j+1)+(n-1) = i+j+n by omega,show i+(j+1)+n+(n-1) = i+j+n+n by omega,
    c.digit_period]
  exact d.symm

theorem Circuit.six (i : ℕ) : 6 ≤ (changes T n i (n+n)).card := by
  rw [changes_add,c.changes_period]
  have := c.three i
  omega

end ConjectureLab.Collatz.Returns.Half
