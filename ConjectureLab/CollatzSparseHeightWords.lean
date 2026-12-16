module

public import ConjectureLab.CollatzSparseHeightTranslations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Integer expansions at every boundary of a translated segment

Choose a common multiplier at most 3^(k*l) by multiplying only the
denominators of the translations actually used. The counting argument uses
chronological order, including a possible equality between the first
two boundary times.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid

open Finset

section

variable {l k x y t r p n s M d : ℕ} {a : ℤ}

theorem odd_mono (x : ℕ) (le : s ≤ t) : oddSteps s x ≤ oddSteps t x := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [oddSteps_add]
  exact Nat.le_add_right _ _

theorem even_mono (x : ℕ) (le : s ≤ t) : s-oddSteps s x ≤ t-oddSteps t x := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [oddSteps_add]
  have := oddSteps_le b (orbit shortcut s x)
  omega

/-- All positions here are true elapsed times. The position 0 in the
index type is reserved for the source term. -/
structure Expansion (l k x t M : ℕ) where
  shift : ℤ
  P : Fin (k+1) → ℕ
  C : Fin (k+1) → ℤ
  start : P 0 = 0
  source : C 0 = (↑(M*x:ℕ):ℤ)
  mono : Monotone P
  bound : ∀ i, P i ≤ t
  trunc : ∀ i, i ≠ 0 → Description l (i.val-1) x (P i)
  size : ∀ i, i ≠ 0 → (C i).natAbs ≤ 2*M*3^l
  last : shift.natAbs ≤ M*3^l
  nz : (↑(M*orbit shortcut t x:ℕ):ℤ) + shift ≠ 0
  sum_eq : (∑ i, C i * (2:ℤ)^P i * 3^(oddSteps t x - oddSteps (P i) x)) =
    2^t * ((↑(M*orbit shortcut t x:ℕ):ℤ)+shift)

namespace Expansion

variable (w : Expansion l k x t M) {a b : ℤ}

def term (i : Fin (k+1)) : ℤ :=
  w.C i * 2^w.P i * 3^(oddSteps t x - oddSteps (w.P i) x)

def nil (px : 0 < x) (pm : 0 < M) : Expansion l 0 x 0 M where
  shift := 0
  P := fun _ => 0
  C := fun _ => (↑(M*x:ℕ):ℤ)
  start := rfl
  source := rfl
  mono := monotone_const
  bound _ := le_rfl
  trunc i ne := (ne (Fin.ext (by omega))).elim
  size i ne := (ne (Fin.ext (by omega))).elim
  last := by simp
  nz := by simp only [orbit,add_zero]; positivity
  sum_eq := by simp [orbit]

def nextP : Fin (k+2) → ℕ := Fin.snoc w.P t
def nextC (a : ℤ) : Fin (k+2) → ℤ := Fin.snoc w.C (a-w.shift)

theorem next_mono : Monotone w.nextP := by
  intro i j ij
  cases i using Fin.lastCases with
  | last =>
    have e : j = Fin.last (k+1) := le_antisymm (Fin.le_last _) ij
    rw [e]
  | cast i =>
    cases j using Fin.lastCases with
    | last => simpa only [nextP,Fin.snoc_last,Fin.snoc_castSucc] using w.bound i
    | cast j =>
      simp only [nextP,Fin.snoc_castSucc]
      exact w.mono (by simpa using ij)

theorem next_sum
    (link : (2:ℤ)^r * (↑(M*orbit shortcut r (orbit shortcut t x):ℕ)+b) =
      3^oddSteps r (orbit shortcut t x) * (↑(M*orbit shortcut t x:ℕ)+a)) :
    (∑ i, w.nextC a i * (2:ℤ)^w.nextP i *
      3^(oddSteps (t+r) x - oddSteps (w.nextP i) x)) =
      2^(t+r) * ((↑(M*orbit shortcut (t+r) x:ℕ):ℤ)+b) := by
  have h (i : Fin (k+1)) :
      w.C i * (2:ℤ)^w.P i * 3^(oddSteps (t+r) x - oddSteps (w.P i) x) =
      w.term i * 3^oddSteps r (orbit shortcut t x) := by
    have le := odd_mono x (w.bound i)
    rw [oddSteps_add,show oddSteps t x + oddSteps r (orbit shortcut t x) - oddSteps (w.P i) x =
      (oddSteps t x - oddSteps (w.P i) x) + oddSteps r (orbit shortcut t x) by omega,
      pow_add]
    unfold term
    ring
  have total : (∑ i, w.term i) = (2:ℤ)^t * ((↑(M*orbit shortcut t x:ℕ):ℤ)+w.shift) :=
    w.sum_eq
  rw [Fin.sum_univ_castSucc]
  simp only [nextP,nextC,Fin.snoc_castSucc,Fin.snoc_last,h,← sum_mul,total]
  rw [oddSteps_add,Nat.add_sub_cancel_left,shortcut_orbit_add,pow_add]
  linear_combination -(2:ℤ)^t * link

def extend (prev : Description l k x t) (left : a.natAbs ≤ M*3^l) (size : b.natAbs ≤ M*3^l)
    (nz : (↑(M*orbit shortcut t x:ℕ):ℤ)+a ≠ 0)
    (link : (2:ℤ)^r * (↑(M*orbit shortcut r (orbit shortcut t x):ℕ)+b) =
      3^oddSteps r (orbit shortcut t x) * (↑(M*orbit shortcut t x:ℕ)+a)) :
    Expansion l (k+1) x (t+r) M where
  shift := b
  P := w.nextP
  C := w.nextC a
  start := by
    change w.nextP (Fin.castSucc (0:Fin (k+1))) = 0
    rw [nextP,Fin.snoc_castSucc,w.start]
  source := by
    change w.nextC a (Fin.castSucc (0:Fin (k+1))) = _
    rw [nextC,Fin.snoc_castSucc,w.source]
  mono := w.next_mono
  bound i := by
    cases i using Fin.lastCases with
    | last => simp [nextP]
    | cast i =>
      simp only [nextP,Fin.snoc_castSucc]
      exact (w.bound i).trans (Nat.le_add_right _ _)
  trunc i ne := by
    cases i using Fin.lastCases with
    | last => simpa only [nextP,Fin.snoc_last,Fin.val_last,Nat.add_sub_cancel] using prev
    | cast i =>
      rw [nextP,Fin.snoc_castSucc]
      exact w.trunc i (fun h => ne (by rw [h]; rfl))
  size i ne := by
    cases i using Fin.lastCases with
    | last =>
      rw [nextC,Fin.snoc_last]
      exact (Int.natAbs_sub_le a w.shift).trans
        ((Nat.add_le_add left w.last).trans_eq (by ring))
    | cast i =>
      rw [nextC,Fin.snoc_castSucc]
      exact w.size i (fun h => ne (by rw [h]; rfl))
  last := size
  nz := by
    rw [shortcut_orbit_add]
    intro z
    exact (mul_ne_zero (by positivity) nz) (link.symm.trans (by rw [z,mul_zero]))
  sum_eq := w.next_sum link

end Expansion

theorem expansions (px : 0 < x) (e : Description l k x t) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 3^(k*l) ∧
      ∀ M : ℕ, 0 < M → d ∣ M → Nonempty (Expansion l k x t M) := by
  induction e with
  | nil =>
    exact ⟨1,by decide,by simp,fun _ pm _ => ⟨Expansion.nil px pm⟩⟩
  | @step k x t r prev next ih =>
    obtain ⟨d,pd,le,h⟩ := ih px
    obtain ⟨a,pa,al,f⟩ := next.clear
    refine ⟨d*a,Nat.mul_pos pd pa,?_,?_⟩
    · rw [Nat.succ_mul,pow_add]
      exact Nat.mul_le_mul le al
    intro M pm dv
    obtain ⟨w⟩ := h M pm (dvd_trans (dvd_mul_right _ _) dv)
    obtain ⟨c,b,lc,sz,nz,link⟩ := f M pm (dvd_trans (dvd_mul_left _ _) dv)
    exact ⟨w.extend prev lc sz nz link⟩

/-- Maximize a linear function of length and block count. This chooses
the prefix before any vanishing subsums are removed. -/
structure Prefix (K l x t : ℕ) where
  count : ℕ
  time : ℕ
  cover : Description l count x time
  quota : count ≤ K
  within : time ≤ t
  keep : 2047*t ≤ 2048*time
  suffix : ∀ i ≤ count, ∀ r ≤ time, Description l i x r →
    t*(count-i) ≤ 2048*K*(time-r)

theorem prefix_exists {K : ℕ} (pk : 0 < K) (budget : k ≤ K) (e : Description l k x t) :
    Nonempty (Prefix K l x t) := by
  classical
  let candidates := ((range (K+1)) ×ˢ range (t+1)).filter
    (fun u : ℕ × ℕ => Description l u.1 x u.2)
  let score := fun u : ℕ × ℕ => 2048*K*u.2 + t*(K-u.1)
  have start : (k,t) ∈ candidates := mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,e⟩
  obtain ⟨⟨j,s⟩,good,best⟩ := exists_max_image candidates score ⟨_,start⟩
  have cov : Description l j x s := (mem_filter.mp good).2
  obtain ⟨hj,hs⟩ := mem_product.mp (mem_filter.mp good).1
  have jk : j ≤ K := Nat.le_of_lt_succ (mem_range.mp hj)
  have st : s ≤ t := Nat.le_of_lt_succ (mem_range.mp hs)
  refine ⟨⟨j,s,cov,jk,st,?_,?_⟩⟩
  · have a : 2048*K*t + t*(K-k) ≤ 2048*K*s + t*(K-j) := best _ start
    have b := Nat.mul_le_mul_left t (Nat.sub_le K j)
    apply Nat.le_of_mul_le_mul_right _ pk
    nlinarith only [a,b,Nat.zero_le (t*(K-k))]
  intro i ij r rs c
  have hit : (i,r) ∈ candidates := mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,c⟩
  have a : 2048*K*r + t*(K-i) ≤ 2048*K*s + t*(K-j) := best _ hit
  rw [show K-i=K-j+(j-i) by omega,Nat.mul_add] at a
  rw [Nat.mul_sub (2048*K)]
  omega

end
end ConjectureLab.Collatz.Sparse.HeightGrid
