module

public import ConjectureLab.CollatzFoldBudget
public import ConjectureLab.CollatzHeightWindows
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Distinct windows with paired level codes

A label records at least the pivot. The same pairing must serve every
window with that pivot. A short window may use extra labels to distinguish
endpoints.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

open Finset FoldCode

variable {M n p b d L : ℕ} {Y T : ℕ → ℕ}

/-- The label determines the pivot. Together with the levels it determines
the starting odd integer among the high runs under consideration. -/
structure FoldCode.Labels (M n L : ℕ) where
  tag : Fin n → (ℕ → ℕ) → Fin L
  pivot : ∀ {k l : Fin n} {Y Z : ℕ → ℕ}, tag k Y = tag l Z → k = l
  decode : ∀ {k : Fin n} {Y T Z U : ℕ → ℕ}, Run Y T → Run Z U →
    (∀ i, 2^71 ≤ orbit step i (Y 0)) → (∀ i, 2^71 ≤ orbit step i (Z 0)) →
    Pivot M n Y T k → Pivot M n Z U k →
    (∀ i < n, Y i ≤ M) → (∀ i < n, Z i ≤ M) →
    (∀ i < n, tier M (Y i) = tier M (Z i)) → tag k Y = tag k Z → Y 0 = Z 0

/-- The pivot alone suffices when the last interval is short enough. -/
def FoldCode.basicLabels (z : M ≤ 4*3^(n-1)) : Labels M n n where
  tag := fun k _ => k
  pivot := fun e => e
  decode := fun r s _ _ a b u v e _ => r.pivot_decode s z a b u v e

theorem Run.tagged_word_count (r : Run Y T) (h : ∀ k, 2^71 ≤ orbit step k (Y 0))
    (pos : 0 < n) (l : n ≤ 665) (labels : Labels M n L) (a : 665*p ≤ 276*(n-1))
    (S : Finset ℕ) (u : Set.InjOn Y S) (c : ∀ i ∈ S, ∀ j < n, Y (i+j) ≤ M)
    (v : ∀ i ∈ S, tierSum M (fun j => Y (i+j)) n ≤ b) :
    S.card ≤ L * pairCapacity n p b := by
  choose P order using fun k : Fin n => pairing k a
  have encode (i : S) : ∃ w : Fin n × PairBudget n p b,
      Pivot M n (fun j => Y (i.val+j)) (fun j => T (i.val+j)-T i.val) w.1 ∧
      (P w.1).Codes (fun j => tier M (Y (i.val+j))) w.2 := by
    obtain ⟨k,q⟩ := (r.shift i.val).pivot (r.high_shift h i.val) pos l (c i.val i.property)
    have s : ∑ j : Fin n, tier M (Y (i.val+j)) ≤ b := by
      rw [Fin.sum_univ_eq_sum_range (fun j => tier M (Y (i.val+j)))]
      exact v i.val i.property
    obtain ⟨w,e⟩ := (P k).code (order k (r.shift i.val) q) s
    exact ⟨⟨k,w⟩,q,e⟩
  choose W ok using encode
  let F := fun i : S => (labels.tag (W i).1 (fun j => Y (i.val+j)), (W i).2)
  have inj : Function.Injective F := by
    intro i j eq
    have label : labels.tag (W i).1 (fun t => Y (i.val+t)) =
        labels.tag (W j).1 (fun t => Y (j.val+t)) := congrArg Prod.fst eq
    have word := congrArg (fun q : Fin L × PairBudget n p b => q.2) eq
    have same : W i = W j := Prod.ext (labels.pivot label) word
    have s := ok i
    rw [same] at s label
    obtain ⟨k,e⟩ := s
    obtain ⟨g,q⟩ := ok j
    have t := (P (W j).1).decode (order _ (r.shift i.val) k) (order _ (r.shift j.val) g) e q
    have y := labels.decode (r.shift i.val) (r.shift j.val) (r.high_shift h _) (r.high_shift h _)
      k g (c i.val i.property) (c j.val j.property) (fun m hm => congrFun t ⟨m,hm⟩) label
    exact Subtype.ext (u i.property j.property (by simpa only [add_zero] using y))
  have s := Fintype.card_le_of_injective F inj
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,pair_size] at s
  exact s

theorem Run.paired_word_count (r : Run Y T) (h : ∀ k, 2^71 ≤ orbit step k (Y 0))
    (pos : 0 < n) (l : n ≤ 665) (z : M ≤ 4*3^(n-1)) (a : 665*p ≤ 276*(n-1))
    (S : Finset ℕ) (u : Set.InjOn Y S) (c : ∀ i ∈ S, ∀ j < n, Y (i+j) ≤ M)
    (v : ∀ i ∈ S, tierSum M (fun j => Y (i+j)) n ≤ b) :
    S.card ≤ n * pairCapacity n p b :=
  r.tagged_word_count h pos l (basicLabels z) a S u c v

def FoldCode.tagTotal (n p L u : ℕ) := ∑ b ∈ range u, L * pairCapacity n p b

def FoldCode.pairTotal (n p u : ℕ) := ∑ b ∈ range u, n * pairCapacity n p b

theorem Run.tagged_windows (r : Run Y T) (h : ∀ k, 2^71 ≤ orbit step k (Y 0))
    (pos : 0 < n) (l : n ≤ 665) (labels : Labels M n L) (a : 665*p ≤ 276*(n-1))
    (unique : Set.InjOn Y (range d)) (u : ℕ) :
    u*(d+1-n) ≤ tagTotal n p L u + n*tierSum M Y d + u*n*(exceed M Y d).card := by
  apply window_bound (fun b => L * pairCapacity n p b) _ u
  intro b
  apply r.tagged_word_count h pos l labels a
  · apply unique.mono
    intro i hi
    have := mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1
    exact mem_range.mpr (by omega)
  · exact fun _ hi => (mem_filter.mp (mem_filter.mp hi).1).2
  exact fun _ hi => (mem_filter.mp hi).2

theorem Run.paired_windows (r : Run Y T) (h : ∀ k, 2^71 ≤ orbit step k (Y 0))
    (pos : 0 < n) (l : n ≤ 665) (z : M ≤ 4*3^(n-1)) (a : 665*p ≤ 276*(n-1))
    (unique : Set.InjOn Y (range d)) (u : ℕ) :
    u*(d+1-n) ≤ pairTotal n p u + n*tierSum M Y d + u*n*(exceed M Y d).card :=
  r.tagged_windows h pos l (basicLabels z) a unique u

end ConjectureLab.Collatz.Returns
