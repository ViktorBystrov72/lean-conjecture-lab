module

public import ConjectureLab.CollatzHeightDecode
public import ConjectureLab.CollatzHeightMiss
import Mathlib.Data.Fintype.Sum

/-!
# Frequent excursions above four times a verified floor

An orbit missing one cannot have a long division gap while its odd
input is at most four times the verified floor. This strengthens the
unconditional count for the smaller band. The verification hypothesis
comes for free at a least counterexample, even for an aperiodic orbit.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

open Finset Contacts

variable {Y T : ℕ → ℕ} {m n x : ℕ}

theorem double_capacity : Fintype.card DoubleCode = 49011052493 := by
  unfold DoubleCode
  rw [Fintype.card_sum,Paths.wide_count,Paths.narrow_count]

private theorem shifted_bad (r : Run Y T) (b : ¬ReachesOne step (Y 0)) (s : ℕ) :
    ¬ReachesOne step (Y (s+0)) := by
  rw [add_zero,← (r.follow s).1]
  exact (later (by have := r.odd 0; omega) b _).2

theorem Verified.four_count (v : Verified m) (p : 2^71 ≤ m) (w : m < 2^75)
    (r : Run Y T) (b : ¬ReachesOne step (Y 0))
    (S : Finset ℕ) (unique : Set.InjOn Y S)
    (h : ∀ i ∈ S, Inside m 40 (fun j => Y (i+j))) : S.card ≤ 49011052493 := by
  have e (i : S) := (r.shift i.val).double_code p
    (v.quick (r.shift i.val) (shifted_bad r b i.val) (h i.val i.property)) (h i.val i.property)
  choose C a using e
  have f : Function.Injective C := by
    intro i j q
    have z := a i
    rw [q] at z
    have g := (r.shift i.val).double_decode (r.shift j.val) p w z (a j)
      (h i.val i.property) (h j.val j.property)
    apply Subtype.ext
    exact unique i.property j.property (by simpa only [add_zero] using g)
  simpa only [Fintype.card_coe,double_capacity] using Fintype.card_le_of_injective C f

def aboveFour (Y : ℕ → ℕ) (m n : ℕ) := (range n).filter fun i => 4*m < Y i

/-- Each high point can belong to at most 48 overlapping windows. -/
theorem Verified.four_frequency (v : Verified m) (p : 2^71 ≤ m) (w : m < 2^75)
    (r : Run Y T) (b : ¬ReachesOne step (Y 0)) (unique : Set.InjOn Y (range n)) :
    n ≤ 49011052493 + 47 + 48*(aboveFour Y m n).card := by
  classical
  let P (i : ℕ) := Inside m 40 (fun j => Y (i+j))
  let S := (range (n-47)).filter P
  let B := (range (n-47)).filter (fun i => ¬P i)
  have good : S.card ≤ 49011052493 := by
    apply v.four_count p w r b
    · apply unique.mono
      intro i hi
      have := mem_range.mp (mem_filter.mp hi).1
      exact mem_range.mpr (by omega)
    exact fun i hi => (mem_filter.mp hi).2
  have floor (i : ℕ) : m ≤ Y i := by
    rw [← (r.follow i).1]
    exact v.high (by have := r.odd 0; omega) b _ _ le_rfl
  have cover : B ⊆ ((aboveFour Y m n) ×ˢ range 48).image (fun q => q.1-q.2) := by
    intro i hi
    obtain ⟨u,a⟩ := mem_filter.mp hi
    have t := mem_range.mp u
    unfold P Inside at a
    push Not at a
    obtain ⟨j,l,g⟩ := a
    have := g (floor _)
    exact mem_image.mpr ⟨(i+j,j),mem_product.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (by dsimp; omega),by dsimp; omega⟩,mem_range.mpr l⟩,Nat.add_sub_cancel _ _⟩
  have bad := (card_le_card cover).trans card_image_le
  rw [card_product,card_range] at bad
  have total : S.card+B.card = n-47 := (card_filter_add_card_filter_not P).trans (card_range _)
  omega

private theorem distinct (v : Verified m) (p : 2^71 ≤ m) (r : Run Y T)
    (b : ¬ReachesOne step (Y 0)) (l : n ≤ 72057431991) : Set.InjOn Y (range n) := by
  have high (k : ℕ) := p.trans (v.high (by have := r.odd 0; omega) b k k le_rfl)
  intro i g j h e
  have := mem_range.mp g
  have := mem_range.mp h
  rcases lt_trichotomy i j with t|t|t
  · exact (r.separated high t (by omega) e).elim
  · exact t
  exact (r.separated high t (by omega) e.symm).elim

theorem Verified.four_outside (v : Verified m) (p : 2^71 ≤ m) (w : m < 2^75)
    (r : Run Y T) (b : ¬ReachesOne step (Y 0)) (s : ℕ) :
    ∃ i, s ≤ i ∧ i < s+49011052541 ∧ 4*m < Y i := by
  have a := shifted_bad r b s
  have f := v.four_frequency p w (r.shift s) a (distinct v p (r.shift s) a
    (by decide : 49011052541 ≤ 72057431991))
  obtain ⟨i,d⟩ := card_pos.mp
    (show 0 < (aboveFour (fun i => Y (s+i)) m 49011052541).card by omega)
  obtain ⟨l,t⟩ := mem_filter.mp d
  have := mem_range.mp l
  exact ⟨s+i,by omega,by omega,t⟩

theorem Verified.four_sliding (v : Verified m) (p : 2^71 ≤ m) (w : m < 2^75)
    (r : Run Y T) (b : ¬ ReachesOne step (Y 0)) (s : ℕ) :
    ∃ A : Finset ℕ, 480132906 ≤ A.card ∧ ∀ y ∈ A, y%2 = 1 ∧ 4*m < y ∧
      12*m < step y ∧ ∃ i, s ≤ i ∧ i < s+72057431991 ∧ Y i = y := by
  have a := shifted_bad r b s
  have u := distinct v p (r.shift s) a (n:=72057431991) le_rfl
  have f := v.four_frequency p w (r.shift s) a u
  let F := fun i => Y (s+i)
  refine ⟨(aboveFour F m 72057431991).image F,?_,?_⟩
  · have sub : aboveFour F m 72057431991 ⊆ range 72057431991 := filter_subset _ _
    rw [card_image_of_injOn (u.mono sub)]
    unfold F
    omega
  intro y h
  obtain ⟨i,g,rfl⟩ := mem_image.mp h
  obtain ⟨l,z⟩ := mem_filter.mp g
  have := mem_range.mp l
  have o : F i%2 = 1 := r.odd _
  exact ⟨o,z,by rw [step,ite_eq_right (by omega)]; omega,s+i,by omega,by omega,rfl⟩

/-- The floor is the putative least miss itself. No verified prefix is assumed. -/
theorem least_four (b : LeastMiss x) (p : 2^71 ≤ x) (w : x < 2^75) :
    ∃ Y T : ℕ → ℕ, Run Y T ∧ Y 0 = x ∧ ∀ s,
      ∃ A : Finset ℕ, 480132906 ≤ A.card ∧ ∀ y ∈ A, y%2 = 1 ∧ 4*x < y ∧
        12*x < step y ∧ ∃ i, s ≤ i ∧ i < s+72057431991 ∧ Y i = y := by
  obtain ⟨Y,T,r,o⟩ := run_exists (show x%2=1 by have := (least_profile b).1; omega)
  exact ⟨Y,T,r,o,(least_verified b).four_sliding p w r (by rw [o]; exact b.miss)⟩

end ConjectureLab.Collatz.Returns
