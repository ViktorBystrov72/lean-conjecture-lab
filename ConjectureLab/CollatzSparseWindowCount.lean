module

public import ConjectureLab.CollatzSparseWindowList
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting the actual starting integers

Across the entire interval each long pair is represented by
a point in a triangle of n squared entries. In the upper half
there are at most two sources per normalized representative.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive
namespace TwoRuns

open Finset

section

variable {n a b c x y z k h i j D t s : ℕ}

def starts (n k : ℕ) :=
  (range n).biUnion fun i =>
    ((range (2*i+1)).filter fun j =>
      n+k < score 1 n (i+1) (j+1)).image fun j => candidate n (i+1) (j+1)

theorem mem_starts : x ∈ starts n k ↔ ∃ a c, Excess n k x a c := by
  constructor
  · intro mem
    obtain ⟨i,hi,sub⟩ := mem_biUnion.mp mem
    obtain ⟨j,hj,rfl⟩ := mem_image.mp sub
    obtain ⟨lt,v⟩ := mem_filter.mp hj
    rw [mem_range] at hi lt
    exact ⟨i+1,j+1,Excess.of_entry hi (Nat.succ_pos _) (by omega) v⟩
  rintro ⟨a,c,e⟩
  obtain ⟨pa,an,lim⟩ := e.bits
  obtain ⟨eq,high⟩ := e.entry
  have cp := e.zeros
  refine mem_biUnion.mpr ⟨a-1,mem_range.mpr (by omega),?_⟩
  refine mem_image.mpr ⟨c-1,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,?_⟩
  · rwa [Nat.sub_add_cancel pa,Nat.sub_add_cancel cp]
  rwa [Nat.sub_add_cancel pa,Nat.sub_add_cancel cp]

theorem odd_sum (n : ℕ) : ∑ i ∈ range n, (2*i+1) = n^2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; ring

theorem starts_bound (n k : ℕ) : (starts n k).card ≤ n^2 := by
  unfold starts
  apply card_biUnion_le.trans
  rw [← odd_sum]
  apply sum_le_sum
  intro i _
  exact card_image_le.trans ((card_filter_le _ _).trans (card_range _).le)

theorem catalog_image (n k : ℕ) :
    (starts n k).image representative=catalog n k := by
  ext y
  simp only [mem_image,mem_starts,catalog_iff]
  constructor
  · rintro ⟨x,⟨a,c,e⟩,rfl⟩
    exact ⟨_,_,_,e,rfl⟩
  rintro ⟨x,a,c,e,rfl⟩
  exact ⟨_,⟨_,_,e⟩,rfl⟩

theorem same_rep (same : representative x=representative y) (le : offset x ≤ offset y) :
    2^(offset y-offset x)*(y+1)=3^(offset y-offset x)*(x+1) := by
  have p := (representative_eq x).1
  have q := (representative_eq y).1
  rw [same] at p
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (offset x))
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le le,q,
    mul_left_comm (2^offset x),p,← mul_assoc,← pow_add,Nat.sub_add_cancel le]

theorem two_per_rep (same : representative x=representative y)
    (parity : offset x%2=offset y%2) (le : offset x ≤ offset y)
    (lower : 2^n ≤ 2*(x+1)) (upper : y < 2^n) : x=y := by
  have eq := same_rep same le
  rcases le_or_gt (offset y-offset x) 1 with short|long
  · rw [show offset y-offset x=0 by omega,pow_zero,pow_zero] at eq
    omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 2 ≤ offset y-offset x by omega)
  have r : 2*2^(offset y-offset x) < 3^(offset y-offset x) := by
    rw [hj,pow_add,pow_add]
    linarith only [Nat.pow_le_pow_left (by decide : 2 ≤ 3) j,Nat.two_pow_pos j]
  have v := Nat.mul_lt_mul_of_pos_right r (Nat.succ_pos x)
  have u := Nat.mul_le_mul_left (2^(offset y-offset x)) ((show y+1 ≤ 2^n from upper).trans lower)
  linarith only [u,v,eq]

def upperHalf (n k : ℕ) := (starts n k).filter fun x => 2^n ≤ 2*(x+1)

theorem upperHalf_bound (n k : ℕ) : (upperHalf n k).card ≤ 2*(catalog n k).card := by
  let f := fun x => (representative x,offset x%2)
  have pick : ∀ z ∈ upperHalf n k, representative z ∈ catalog n k ∧
      2^n ≤ 2*(z+1) ∧ z < 2^n := by
    intro z hz
    obtain ⟨s,lo⟩ := mem_filter.mp hz
    obtain ⟨a,c,e⟩ := mem_starts.mp s
    exact ⟨e.listed,lo,e.size⟩
  have inj : Set.InjOn f (upperHalf n k) := by
    intro x hx y hy eq
    obtain ⟨_,lx,ux⟩ := pick _ hx
    obtain ⟨_,ly,uy⟩ := pick _ hy
    have same := congrArg Prod.fst eq
    have parity := congrArg Prod.snd eq
    rcases le_total (offset x) (offset y) with le|le
    · exact two_per_rep same parity le lx uy
    exact (two_per_rep same.symm parity.symm le ly ux).symm
  have sub : (upperHalf n k).image f ⊆ (catalog n k) ×ˢ range 2 := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_product.mpr ⟨(pick _ hx).1,mem_range.mpr (Nat.mod_lt _ (by decide))⟩
  simpa only [card_product,card_range,card_image_iff.mpr inj,mul_comm] using card_le_card sub

theorem upperHalf_size {r : ℕ} (span : k+1+2*n ≤ (k+1)*2^r) :
    (upperHalf n k).card ≤ 4*n*(r+1) := by
  refine (upperHalf_bound _ _).trans ?_
  have h := Nat.mul_le_mul_left 2 (catalog_bound span)
  linarith only [h]

end
end TwoRuns
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
