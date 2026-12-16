module

public import ConjectureLab.CollatzSparseLiftPhase
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting all starts with a bounded first run

For any intervening zero length, each occurring pair of indices
gives one actual start. Its mean over widths is explicit, and the
length of the zero run has a geometric tail.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts

open Frontier Finset

noncomputable section

variable {n m a b c x y z k h i j u v s t r d q w : ℕ}

open scoped Classical

/-- The first run has length at most A. The zero run is unrestricted. -/
def pairs (n k A : ℕ) := (starts n k).filter fun x => (jump x).ones ≤ A

theorem mem_pairs {A : ℕ} : x ∈ pairs n k A ↔ ∃ a ≤ A, ∃ c, Excess n k x a c := by
  rw [pairs,mem_filter,mem_starts]
  constructor
  · rintro ⟨⟨a,c,e⟩,le⟩
    rw [e.jump_eq] at le
    exact ⟨a,le,c,e⟩
  rintro ⟨a,le,c,e⟩
  exact ⟨⟨a,c,e⟩,by rw [e.jump_eq]; exact le⟩

theorem visible_subset (n k A : ℕ) : visible n k A ⊆ pairs n k A := by
  intro x hx
  obtain ⟨e,le⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp e).1).1,le⟩

def sources (n k : ℕ) (i : ℕ × ℕ) :=
  if Occurs n k (i.1+1) (i.2+1) then {candidate n (i.1+1) (i.2+1)} else (∅ : Finset ℕ)

theorem mem_sources {i : ℕ × ℕ} :
    x ∈ sources n k i ↔ Excess n k x (i.1+1) (i.2+1) := by
  by_cases ok : Occurs n k (i.1+1) (i.2+1)
  · obtain ⟨y,e⟩ := ok
    rw [sources,ite_eq_left (show Occurs n k (i.1+1) (i.2+1) from ⟨y,e⟩),mem_singleton]
    exact ⟨fun r => (r.trans e.entry.1).symm ▸ e,fun g => g.entry.1.symm⟩
  rw [sources,ite_eq_right ok]
  exact ⟨fun h => False.elim (notMem_empty _ h),fun e => False.elim (ok ⟨x,e⟩)⟩

theorem sources_card (n k : ℕ) (i : ℕ × ℕ) :
    (sources n k i).card = seen n k (i.1+1) (i.2+1) := by
  unfold sources seen
  split <;> simp

theorem sources_disjoint (n k : ℕ) (S : Finset (ℕ × ℕ)) :
    (↑S : Set (ℕ × ℕ)).PairwiseDisjoint (sources n k) := by
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro x hi hj
  have e := (mem_sources.mp hi).jump_eq.symm.trans (mem_sources.mp hj).jump_eq
  have a := congrArg Jump.ones e
  have c := congrArg Jump.zeros e
  exact ne (Prod.ext (Nat.succ.inj a) (Nat.succ.inj c))

theorem pairs_card (n k A : ℕ) :
    (pairs n k A).card = ∑ i ∈ range A, ∑ j ∈ range (2*A), seen n k (i+1) (j+1) := by
  have eq : pairs n k A = (range A ×ˢ range (2*A)).biUnion (sources n k) := by
    ext x
    rw [mem_pairs,mem_biUnion]
    constructor
    · rintro ⟨a,le,c,e⟩
      obtain ⟨p,_,v⟩ := e.bits
      have cp := e.zeros
      refine ⟨(a-1,c-1),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,
        mem_sources.mpr ?_⟩
      simpa only [Nat.sub_add_cancel p,Nat.sub_add_cancel cp] using e
    rintro ⟨⟨i,j⟩,h,g⟩
    have z := mem_range.mp (mem_product.mp h).1
    exact ⟨i+1,z,j+1,mem_sources.mp g⟩
  rw [eq,card_biUnion (sources_disjoint _ _ _),sum_product]
  simp only [sources_card]

theorem geometric (U : ℕ → ℕ) (k C P : ℕ)
    (bounded : ∀ j < C, 2^(k+(j+1)+2)*U j ≤ P) :
    2^C*(2^(k+2)*(∑ j ∈ range C, U j))+P ≤ 2^C*P := by
  induction C with
  | zero => simp
  | succ C ih =>
    have e := ih (fun j hj => bounded _ (by omega))
    have v := bounded C (by omega)
    rw [show k+(C+1)+2=C+1+(k+2) by omega,pow_add,pow_succ 2 C] at v
    rw [sum_range_succ,pow_succ]
    linarith only [e,v]

theorem mean_column {A N : ℕ} (k : ℕ) (room : 3*A ≤ n) (cut : a ≤ A)
    (cover : N ≤ Frontier.period A*b) :
    2^(k+2)*(∑ j ∈ range (2*A), ∑ i ∈ range N, seen (n+i) k a (j+1)) ≤
      3*(Frontier.period A*b) := by
  have h := geometric (fun j => ∑ i ∈ range N, seen (n+i) k a (j+1))
    k (2*A) (3*(Frontier.period A*b))
    (fun _ hj => seen_bound k (by omega) (by omega) cut cover)
  exact Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans h) (Nat.two_pow_pos _)

theorem mean_pairs {A N : ℕ} (k : ℕ) (room : 3*A ≤ n) (cover : N ≤ Frontier.period A*b) :
    2^(k+2)*(∑ i ∈ range N, (pairs (n+i) k A).card) ≤ 3*A*(Frontier.period A*b) := by
  simp_rw [pairs_card]
  rw [sum_comm,mul_sum]
  calc
    _ ≤ ∑ _i ∈ range A, 3*(Frontier.period A*b) := by
      apply sum_le_sum
      intro i h
      rw [sum_comm]
      exact mean_column k room (mem_range.mp h) cover
    _ = _ := by simp; ring

def longWidths (n N k A r : ℕ) :=
  (range N).filter fun i => r ≤ (pairs (n+i) k A).card

theorem upper_tail {A N : ℕ} (k r : ℕ) (room : 3*A ≤ n) (cover : N ≤ Frontier.period A*b) :
    2^(k+2)*((longWidths n N k A r).card*r) ≤ 3*A*(Frontier.period A*b) := by
  apply le_trans _ (mean_pairs k room cover)
  apply Nat.mul_le_mul_left
  calc
    _ = ∑ _i ∈ longWidths n N k A r, r := by simp
    _ ≤ ∑ i ∈ longWidths n N k A r, (pairs (n+i) k A).card :=
      sum_le_sum fun _ hi => (mem_filter.mp hi).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; exact Nat.zero_le _)

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts
