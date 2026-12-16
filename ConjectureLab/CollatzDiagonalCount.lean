module

public import ConjectureLab.CollatzDiagonalSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Counting sources by the number of predecessors in one block -/

@[expose] public section
namespace ConjectureLab.Collatz.Diagonal

open Partners Positions Delays Finset

variable {P S x y z j h k n m w a b c : ℕ}

noncomputable section

open scoped Classical

def parents (b a y : ℕ) : Finset ℕ :=
  (range (2^b*y+1)).filter fun x => block b a x y

theorem mem_parents : x ∈ parents b a y ↔ block b a x y := by
  rw [parents,mem_filter,mem_range]
  exact ⟨And.right,fun p => ⟨Nat.lt_succ_of_le (Savings.time_bound p.path),p⟩⟩

theorem no_parents (h : 0 < a) (e : 3 ∣ y) : parents b a y = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x v
  obtain ⟨f,g⟩ := (mem_parents.mp v).path
  rw [← f] at e
  exact unit_target (show 0 < oddSteps b x from h.trans_eq g.symm) e

theorem separate (s : Finset ℕ) (b a : ℕ) :
    (↑s : Set ℕ).PairwiseDisjoint (parents b a) := by
  intro x _ y _ h
  exact disjoint_left.mpr fun _ i j => h ((mem_parents.mp i).unique (mem_parents.mp j))

def sources (b a : ℕ) : ℕ → Finset ℕ
  | 0 => {4}
  | n+1 => (sources b a n).biUnion (parents b a)

theorem mem_sources : x ∈ sources b a n ↔ chain b a x n 4 := by
  induction n generalizing x with
  | zero => simp [sources,chain]
  | succ n ih =>
    rw [sources,mem_biUnion,chain_prepend]
    simp only [ih,mem_parents, and_comm]

theorem sources_iff : x ∈ sources b a n ↔ success b a x n := by
  rw [mem_sources]
  constructor
  · intro q
    exact (success_iff (Savings.path_positive (by decide) q.path)).mpr q
  exact fun q => (success_iff q.clock.pos).mp q

def units (s : Finset ℕ) := s.filter fun x => ¬3 ∣ x

theorem units_four : units {4} = {4} := by
  ext x
  rw [units, mem_filter, mem_singleton]
  exact ⟨And.left,fun e => ⟨e,by rw [e]; decide⟩⟩

theorem units_biUnion (s : Finset ℕ) (b a : ℕ) :
    (units (s.biUnion (parents b a))).card =
    ∑ y ∈ s, (units (parents b a y)).card := by
  unfold units
  rw [filter_biUnion]
  apply card_biUnion
  intro x hx y hy h
  exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) (separate s b a hx hy h)

theorem count_lower (h : ∀ y : ℕ, ¬3 ∣ y → c ≤ (units (parents b a y)).card)
    (n : ℕ) : c^n ≤ (units (sources b a n)).card := by
  induction n with
  | zero =>
    simp [sources,units_four]
  | succ n ih =>
    rw [sources,units_biUnion,pow_succ]
    apply (Nat.mul_le_mul_right c ih).trans
    have v : (units (sources b a n)).card * c =
        ∑ y ∈ sources b a n, if ¬3 ∣ y then c else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul]
      rfl
    rw [v]
    apply sum_le_sum
    intro y _
    split
    · exact h y (by assumption)
    · exact Nat.zero_le _

theorem count_exact (p : 0 < a)
    (h : ∀ y : ℕ, ¬3 ∣ y → (units (parents b a y)).card = c)
    (n : ℕ) : (units (sources b a n)).card = c^n := by
  induction n with
  | zero => simp [sources,units_four]
  | succ n ih =>
    rw [sources,units_biUnion,pow_succ,← ih]
    have v : (units (sources b a n)).card * c =
        ∑ y ∈ sources b a n, if ¬3 ∣ y then c else 0 := by
      rw [← sum_filter,sum_const,smul_eq_mul]
      rfl
    rw [v]
    apply sum_congr rfl
    intro y _
    by_cases k : 3 ∣ y
    · simp [no_parents (b:=b) p k, units, k]
    · rw [ite_eq_left k,h y k]

theorem count_all (p : 0 < a)
    (h : ∀ y : ℕ, ¬3 ∣ y → (parents b a y).card = c)
    (n : ℕ) : (sources b a (n+1)).card = (units (sources b a n)).card * c := by
  rw [sources,card_biUnion (separate _ _ _)]
  have v : (units (sources b a n)).card * c =
      ∑ y ∈ sources b a n, if ¬3 ∣ y then c else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul]
    rfl
  rw [v]
  apply sum_congr rfl
  intro y _
  by_cases k : 3 ∣ y
  · simp [no_parents (b:=b) p k,k]
  · rw [ite_eq_left k,h y k]

end
end ConjectureLab.Collatz.Diagonal
