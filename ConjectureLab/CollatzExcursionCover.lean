module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max

/-!
# Covering a binary sequence by high entries and sparse low starts

When a low start sees fewer than t high entries in the next w slots,
including itself, charge the start instead. Every w consecutive slots
then contain at least t charged positions. This avoids a factor w in
the price of one high entry.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Excursion

open Finset

variable {f g : ℕ → ℕ} {w t n L : ℕ}

def mass (f : ℕ → ℕ) (i w : ℕ) := ∑ j ∈ range w, f (i+j)

def sparseStart (f : ℕ → ℕ) (w t i : ℕ) :=
  if f i = 0 ∧ mass f i w < t then 1 else 0

theorem cover (v : ∀ i, f i ≤ 1) (h : t ≤ w)
    (a : ∀ i < w, f i = 0 → mass f i w < t → 1 ≤ g i) :
    t ≤ ∑ i ∈ range w, (f i+g i) := by
  let U := (range w).filter fun i => f i+g i = 0
  by_cases u : U.Nonempty
  · obtain ⟨j,b,c⟩ := exists_min_image U id u
    obtain ⟨j₀,e⟩ := mem_filter.mp b
    have z := mem_range.mp j₀
    have d : t ≤ mass f j w := by
      by_contra! l
      have := a j z (by omega) l
      omega
    have p (i : ℕ) (hi : i ∈ range j) : 1 ≤ f i + g i := by
      have l := mem_range.mp hi
      by_contra! q
      have s : i ∈ U := mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
      have k : j ≤ i := c i s
      omega
    have l := sum_le_sum p
    rw [sum_const,card_range,smul_eq_mul,mul_one] at l
    let k := w-j
    have b₁ : w = j+k := by unfold k; omega
    have b₂ : w = k+j := by unfold k; omega
    have x := sum_le_sum (s:=range j) (fun i _ => v (j+(k+i)))
    rw [sum_const,card_range,smul_eq_mul,mul_one] at x
    have y := sum_le_sum (s:=range k) (fun i _ => Nat.le_add_right (f (j+i)) (g (j+i)))
    rw [mass,b₂,sum_range_add] at d
    rw [b₁,sum_range_add]
    omega
  have p (i : ℕ) (hi : i ∈ range w) : 1 ≤ f i + g i := by
    by_contra! e
    exact u ⟨i,mem_filter.mpr ⟨hi,by omega⟩⟩
  have l := sum_le_sum p
  rw [sum_const,card_range,smul_eq_mul,mul_one] at l
  exact h.trans l

theorem cover_shift (v : ∀ i, f i ≤ 1) (h : t ≤ w) (i : ℕ)
    (a : ∀ j < w, f (i+j) = 0 → mass f (i+j) w < t → 1 ≤ g (i+j)) :
    t ≤ ∑ j ∈ range w, (f (i+j)+g (i+j)) := by
  apply cover (f:=fun j => f (i+j)) (g:=fun j => g (i+j)) (fun _ => v _) h
  simpa only [mass,Nat.add_assoc] using a

theorem cyclic (v : ∀ i, f i ≤ 1) (h : t ≤ w)
    (a : ∀ i, f i = 0 → mass f i w < t → 1 ≤ g i)
    (p : Function.Periodic f n) (q : Function.Periodic g n) :
    t*n ≤ w*((∑ i ∈ range n, f i) + ∑ i ∈ range n, g i) := by
  have x (j : ℕ) :
      ∑ i ∈ range n, (f (i+j)+g (i+j)) = ∑ i ∈ range n, (f i+g i) := by
    have e : ∑ i ∈ range (n+j), (f i+g i) = ∑ i ∈ range (j+n), (f i+g i) := by
      rw [Nat.add_comm n j]
    rw [sum_range_add,sum_range_add] at e
    have a₁ (k : ℕ) := p k
    have a₂ (k : ℕ) := q k
    simp only [Nat.add_comm n,a₁,a₂,Nat.add_comm j] at e
    omega
  have l := sum_le_sum (s:=range n)
    (fun i _ => cover_shift (g:=g) v h i (fun j _ => a (i+j)))
  rw [sum_const,card_range,smul_eq_mul,Nat.mul_comm n,sum_comm] at l
  simpa only [x,sum_const,card_range,smul_eq_mul,sum_add_distrib] using l

/-- Allow the last w-1 starts to be charged without testing a full
window. The integer L is any number of complete windows considered. -/
theorem segment (v : ∀ i, f i ≤ 1) (h : t ≤ w)
    (a : ∀ i < n, f i = 0 → mass f i w < t → 1 ≤ g i)
    (e : L+w ≤ n+1) :
    t*L ≤ w*((∑ i ∈ range n, f i) + ∑ i ∈ range n, g i) := by
  have x (j : ℕ) (u : j ∈ range w) :
      ∑ i ∈ range L, (f (i+j)+g (i+j)) ≤ ∑ i ∈ range n, (f i+g i) := by
    have hj := mem_range.mp u
    have d := sum_le_sum_of_subset_of_nonneg
      (f:=fun i => f i+g i) (range_mono (by omega : j+L ≤ n)) (fun _ _ _ => Nat.zero_le _)
    rw [sum_range_add] at d
    simp only [Nat.add_comm j] at d
    omega
  have d := sum_le_sum (s:=range L) (fun i hi => cover_shift (g:=g) v h i
    (fun j hj => a (i+j) (by have := mem_range.mp hi; omega)))
  rw [sum_const,card_range,smul_eq_mul,Nat.mul_comm L,sum_comm] at d
  have z := d.trans (sum_le_sum x)
  simpa only [sum_const,card_range,smul_eq_mul,sum_add_distrib] using z

theorem sparse_cyclic (v : ∀ i, f i ≤ 1) (h : t ≤ w) (p : Function.Periodic f n) :
    t*n ≤ w*((∑ i ∈ range n, f i) + ∑ i ∈ range n, sparseStart f w t i) := by
  apply cyclic v h (fun i a b => by simp [sparseStart,a,b]) p
  intro i
  have d : mass f (i+n) w = mass f i w := by
    apply sum_congr rfl
    intro j _
    rw [show i+n+j=i+j+n by omega,p (i+j)]
  rw [sparseStart,sparseStart,d,p i]

end ConjectureLab.Collatz.Returns.Excursion
