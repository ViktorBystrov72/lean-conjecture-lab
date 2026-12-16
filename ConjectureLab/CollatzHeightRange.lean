module

public import ConjectureLab.CollatzHeightBand
public import ConjectureLab.CollatzHeightPeriods
import Mathlib.Data.Finset.Prod

/-!
# Forced excursions on a high orbit

A window of fifty odd inputs entirely inside [m, 3.1 m] admits a code
that recovers its starting value. Each excursion can spoil at most fifty
windows. The result uses no external convergence verification.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

open Finset Narrow

variable {Y T : ℕ → ℕ} {x m n k : ℕ}

theorem Run.narrow_count (r : Run Y T) (p : 2^71 ≤ m) (w : m < 2^75)
    (S : Finset ℕ) (unique : Set.InjOn Y S)
    (h : ∀ i ∈ S, Band m (fun j => Y (i+j))) : S.card ≤ 63350767616 := by
  have e (i : S) := (r.shift i.val).encode (h i.val i.property) p
  choose C b using e
  have f : Function.Injective C := by
    intro i j q
    have z := b i
    rw [q] at z
    have g := (r.shift i.val).decode (r.shift j.val) z (b j)
      (h i.val i.property) (h j.val j.property) p w
    apply Subtype.ext
    exact unique i.property j.property (by simpa only [add_zero] using g)
  simpa only [Fintype.card_coe,capacity] using Fintype.card_le_of_injective C f

def excursions (Y : ℕ → ℕ) (m n : ℕ) := (range n).filter fun i => 31*m < 10*Y i

theorem Run.frequency (r : Run Y T) (p : 2^71 ≤ m) (w : m < 2^75)
    (unique : Set.InjOn Y (range n)) (h : ∀ i < n, m ≤ Y i) :
    n ≤ 63350767616 + 49 + 50*(excursions Y m n).card := by
  classical
  let P (i : ℕ) := Band m (fun j => Y (i+j))
  let S := (range (n-49)).filter P
  let B := (range (n-49)).filter (fun i => ¬P i)
  have good : S.card ≤ 63350767616 := by
    apply r.narrow_count p w
    · apply unique.mono
      intro i hi
      have := mem_range.mp (mem_filter.mp hi).1
      exact mem_range.mpr (by omega)
    exact fun i hi => (mem_filter.mp hi).2
  have cover : B ⊆ ((excursions Y m n) ×ˢ range 50).image (fun q => q.1-q.2) := by
    intro i hi
    obtain ⟨u,b⟩ := mem_filter.mp hi
    have v := mem_range.mp u
    unfold P Band at b
    push Not at b
    obtain ⟨j,l,g⟩ := b
    have a : i+j < n := by omega
    refine mem_image.mpr ⟨(i+j,j),mem_product.mpr ⟨?_,mem_range.mpr l⟩,Nat.add_sub_cancel _ _⟩
    exact mem_filter.mpr ⟨mem_range.mpr a,g (h _ a)⟩
  have bad := (card_le_card cover).trans card_image_le
  rw [card_product,card_range] at bad
  have total : S.card+B.card = n-49 := (card_filter_add_card_filter_not P).trans (card_range _)
  omega

/-- Here simplicity is needed only on the first 72,057,431,991 odd inputs. -/
theorem Run.large_set (r : Run Y T) (p : 2^71 ≤ m) (w : m < 2^75)
    (h : ∀ k, m ≤ orbit step k (Y 0)) :
    ∃ A : Finset ℕ, 174133287 ≤ A.card ∧ ∀ y ∈ A, y%2 = 1 ∧ 31*m < 10*y ∧
      ∃ i < 72057431991, Y i = y := by
  have u : Set.InjOn Y (range 72057431991) := by
    intro i l j v e
    have a := mem_range.mp l
    have b := mem_range.mp v
    rcases lt_trichotomy i j with s|s|s
    · exact (r.separated (fun k => p.trans (h k)) s (by omega) e).elim
    · exact s
    exact (r.separated (fun k => p.trans (h k)) s (by omega) e.symm).elim
  have f := r.frequency p w u (fun i _ => (r.follow i).1 ▸ h (T i+i))
  refine ⟨(excursions Y m 72057431991).image Y,?_,?_⟩
  · have sub : excursions Y m 72057431991 ⊆ range 72057431991 := filter_subset _ _
    rw [card_image_of_injOn (u.mono sub)]
    omega
  intro y b
  obtain ⟨i,a,rfl⟩ := mem_image.mp b
  obtain ⟨l,z⟩ := mem_filter.mp a
  exact ⟨r.odd i,z,i,mem_range.mp l,rfl⟩

theorem lap_reduce (p : 0 < k) (e : orbit step k x = x) (t : ℕ) :
    ∃ i < k, orbit step i x = orbit step t x := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases l : t < k
    · exact ⟨t,l,rfl⟩
    obtain ⟨i,u,v⟩ := ih (t-k) (by omega)
    have g := travel k (t-k) x
    rw [Nat.add_sub_of_le (by omega : k ≤ t),e] at g
    exact ⟨i,u,v.trans g.symm⟩

/-- The set consists of distinct odd values on the original closed segment.
The return is allowed to be a multiple of a first return. -/
theorem High.excursions (h : High (2^71) x k) (p : 0 < k) (l : k ≤ 10^12)
    (e : orbit step k x = x) :
    ∃ i < k, let m := orbit step i x
             m%2 = 1 ∧ High m x k ∧ m < 2^75 ∧
             ∃ A : Finset ℕ, 174133287 ≤ A.card ∧
               ∀ y ∈ A, y%2 = 1 ∧ 31*m < 10*y ∧ ∃ j < k, orbit step j x = y := by
  obtain ⟨i,u,o,f⟩ := odd_minimum p (fun t ht => (by decide : 1 ≤ 2^71).trans (h t ht)) e
  obtain ⟨a,b,_,c⟩ := h.low_odd p l e
  have w := (f a b.le).trans_lt c
  obtain ⟨Y,T,r,z⟩ := run_exists o
  have high (t : ℕ) : orbit step i x ≤ orbit step t (Y 0) := by
    rw [z,← travel]
    obtain ⟨j,q,g⟩ := lap_reduce p e (i+t)
    exact g ▸ f j q.le
  obtain ⟨A,d,v⟩ := r.large_set (h i u.le) w high
  refine ⟨i,u,o,f,w,A,d,fun y hy => ?_⟩
  obtain ⟨odd,large,j,_,eq⟩ := v y hy
  obtain ⟨t,s,g⟩ := lap_reduce p e (i+(T j+j))
  refine ⟨odd,large,t,s,g.trans ?_⟩
  rw [travel,← z,(r.follow j).1,eq]

end ConjectureLab.Collatz.Returns
