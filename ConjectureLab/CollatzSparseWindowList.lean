module

public import ConjectureLab.CollatzSparseWindowClock
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A short list of representatives of long pairs

For each c, first lengths in a small interval can lead to at
most one source whose successor integer is prime to 3. All the
other sources reach such representatives by clock transfer.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive
namespace TwoRuns

open Finset

section

variable {n a b c x y z L k h i j D t s : ℕ}

theorem Excess.entry (e : Excess n k x a c) :
    candidate n a c=x ∧ n+k < score 1 n a c := by
  obtain ⟨b,large,d⟩ := e.long
  obtain ⟨an,cc,cap⟩ := dimensions e.pos e.size e.run d
  have v := (value_iff an cc (B:=n+k) (by omega) (by omega) e.size).mpr
    ⟨e.run,b,large,d⟩
  exact ⟨v.1,by rw [score,ite_eq_left (by have := e.pos; omega)]; exact v.2⟩

theorem Excess.of_entry (an : a ≤ n) (cp : 0 < c) (cc : c ≤ 2*n)
    (high : n+k < score 1 n a c) : Excess n k (candidate n a c) a c := by
  obtain ⟨px,size,_,_,w,d,_⟩ := hit (L:=1) (by decide) an cp cc (by omega)
  exact ⟨px,size,cp,w,score 1 n a c-a,by omega,d⟩

def points (n k c : ℕ) :=
  (range (n+1)).filter fun a =>
    n+k < score 1 n a c ∧ ¬3 ∣ candidate n a c+1

theorem mem_points : a ∈ points n k c ↔
    a ≤ n ∧ n+k < score 1 n a c ∧ ¬3 ∣ candidate n a c+1 := by
  simp only [points,mem_filter,mem_range,Nat.lt_succ_iff]

theorem points_le (e : a ∈ points n k c) (f : b ∈ points n k c)
    (cp : 0 < c) (cc : c ≤ 2*n) (ab : a ≤ b)
    (same : a/width k c=b/width k c) : a=b := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le ab
  obtain ⟨an,hi,prim⟩ := mem_points.mp e
  obtain ⟨bn,hj,_⟩ := mem_points.mp f
  have u := Excess.of_entry an cp cc hi
  have v := Excess.of_entry bn cp cc hj
  have w := u.primitive v (grouped same) prim
  omega

theorem points_bound (k : ℕ) (cp : 0 < c) (cc : c ≤ 2*n) :
    (points n k c).card ≤ n/width k c+1 := by
  let f := fun a => a/width k c
  have injective : Set.InjOn f (points n k c) := by
    intro a ea b eb eq
    rcases le_total a b with ab|ba
    · exact points_le ea eb cp cc ab eq
    exact (points_le eb ea cp cc ba eq.symm).symm
  have sub : (points n k c).image f ⊆ range (n/width k c+1) := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.div_le_div_right (mem_points.mp ha).1))
  simpa only [card_range,card_image_iff.mpr injective] using card_le_card sub

def catalog (n k : ℕ) :=
  (range (2*n)).biUnion fun i =>
    (points n k (i+1)).image fun a => candidate n a (i+1)

theorem mem_catalog :
    x ∈ catalog n k ↔ (¬3 ∣ x+1) ∧ ∃ a c, Excess n k x a c := by
  constructor
  · intro mem
    obtain ⟨i,lt,sub⟩ := mem_biUnion.mp mem
    obtain ⟨a,h,rfl⟩ := mem_image.mp sub
    obtain ⟨an,high,prim⟩ := mem_points.mp h
    exact ⟨prim,a,i+1,Excess.of_entry an (Nat.succ_pos _) (mem_range.mp lt) high⟩
  rintro ⟨prim,a,c,e⟩
  obtain ⟨_,an,lim⟩ := e.bits
  have cp := e.zeros
  obtain ⟨eq,high⟩ := e.entry
  refine mem_biUnion.mpr ⟨c-1,mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_add_cancel cp]
  exact mem_image.mpr ⟨a,mem_points.mpr ⟨an,high,by rwa [eq]⟩,eq⟩

theorem Excess.listed (e : Excess n k x a c) : representative x ∈ catalog n k :=
  mem_catalog.mpr ⟨(representative_eq x).2.1,_,_,e.normalize⟩

theorem representative_fixed (prim : ¬3 ∣ x+1) : representative x=x := by
  have z : stripThree (x+1)=(0,x+1) := by rw [stripThree, dite_eq_right (fun h => prim h.2)]
  simp [representative,offset,z]

theorem catalog_iff :
    y ∈ catalog n k ↔ ∃ x a c, Excess n k x a c ∧ representative x=y := by
  constructor
  · intro mem
    obtain ⟨prim,a,c,h⟩ := mem_catalog.mp mem
    exact ⟨y,a,c,h,representative_fixed prim⟩
  rintro ⟨x,a,c,e,rfl⟩
  exact e.listed

theorem harmonic (N k t r : ℕ) (span : k+1+t ≤ (k+1)*2^r) :
    ∑ i ∈ range t, N/(k+1+i) ≤ N*r := by
  induction r generalizing t with
  | zero =>
    rw [pow_zero,mul_one] at span
    rw [show t=0 by omega]
    simp
  | succ r ih =>
    rw [pow_succ,← mul_assoc] at span
    let b := (k+1)*2^r
    have cap : k+1+t ≤ b*2 := span
    have base : k+1 ≤ b := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    let d := b-(k+1)
    have eq : k+1+d=b := Nat.add_sub_of_le base
    rcases le_or_gt t d with lt|le
    · exact (ih t (by change k+1+t ≤ b; omega)).trans (Nat.mul_le_mul_left N (by omega))
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le le.le
    rw [sum_range_add,Nat.mul_succ]
    apply Nat.add_le_add (ih d eq.le)
    calc
      _ ≤ ∑ _i ∈ range s, N/b := by
        apply sum_le_sum
        intro i _
        exact Nat.div_le_div_left (by omega) (by omega)
      _ = s*(N/b) := by simp
      _ ≤ b*(N/b) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ N := Nat.mul_div_le N b

theorem point_width (n k c : ℕ) (cp : 0 < c) :
    n/width k c ≤ (2*n)/(k+c) := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < k+c)).mpr
  have scale : k+c ≤ 2*width k c := by unfold width; omega
  have a := Nat.mul_le_mul_left (n/width k c) scale
  have b := Nat.div_mul_le_self n (width k c)
  linarith only [a,b]

theorem catalog_bound {r : ℕ} (span : k+1+2*n ≤ (k+1)*2^r) :
    (catalog n k).card ≤ 2*n*(r+1) := by
  unfold catalog
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ i ∈ range (2*n), (2*n/(k+1+i)+1) := by
      apply sum_le_sum
      intro i hi
      apply card_image_le.trans
      have p := points_bound k (Nat.succ_pos i) (mem_range.mp hi)
      have h := point_width n k (i+1) (Nat.succ_pos _)
      rw [show k+(i+1)=k+1+i by omega] at h
      exact p.trans (Nat.add_le_add_right h _)
    _ ≤ 2*n*(r+1) := by
      rw [sum_add_distrib,Nat.mul_succ]
      exact Nat.add_le_add (harmonic _ _ _ _ span) (by simp)

theorem catalog_size (n k : ℕ) :
    (catalog n k).card ≤ 2*n*(Nat.clog 2 (2*n+1)+1) := by
  have w := Nat.le_pow_clog (by decide : 1 < 2) (2*n+1)
  apply catalog_bound
  exact le_trans (by nlinarith) (Nat.mul_le_mul_left (k+1) w)

/-- One bounded run evaluation per representative suffices for
every input with a long pair, including inputs rejected by the decoder. -/
theorem Excess.lookup (e : Excess n k x a c) (i : ℕ) :
    representative x ∈ catalog n k ∧
      firstTime i x=(firstTime i (representative x)).map (fun u => u-2*offset x) := by
  refine ⟨e.listed,?_⟩
  rw [e.rep_time]
  cases firstTime i x <;> simp

end
end TwoRuns
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
