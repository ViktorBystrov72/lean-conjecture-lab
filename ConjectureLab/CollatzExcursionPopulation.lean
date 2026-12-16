module

public import ConjectureLab.CollatzExcursionPool
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sparse excursions above physical bands

A bound for all translates of the restricted source family implies a
lower bound for the number of actual high inputs. The cyclic and open
versions share the same pool. In the latter the final incomplete
windows are paid separately.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Excursion

noncomputable section
open Finset

variable {m k n b t C : ℕ} {X T : ℕ → ℕ} {z : ℝ}

def above (m k : ℕ) (X : ℕ → ℕ) (n : ℕ) :=
  ((range n).filter fun i => 2^(k+1)*m < X i).card

theorem strip (r : Run X T) (v : Set.InjOn X (range n)) (m k b : ℕ) :
    ∑ i ∈ range n, hot m k b (X i) ≤ above m k X n + 2^(k+1)*b := by
  let B := (range n).filter fun i => X i ≤ 2^(k+1)*m ∧ 2^(k+1)*m ≤ X i+2^(k+1)*b
  have c : B.card ≤ (range (2^(k+1)*b)).card := by
    apply card_le_card_of_injOn (fun i => X i+2^(k+1)*b - 2^(k+1)*m)
    · intro i hi
      obtain ⟨_,h,u⟩ := mem_filter.mp hi
      have e : X i ≠ 2^(k+1)*m := by
        intro d
        have p := r.odd i
        rw [d,pow_succ',Nat.mul_assoc] at p
        omega
      exact mem_range.mpr (by dsimp only; omega)
    intro i hi j hj e
    obtain ⟨s,_,y⟩ := mem_filter.mp hi
    obtain ⟨a,_,u⟩ := mem_filter.mp hj
    exact v s a (by dsimp only at e; omega)
  rw [card_range] at c
  have l : ((range n).filter fun i => 2^(k+1)*m ≤ X i+2^(k+1)*b) ⊆
      ((range n).filter fun i => 2^(k+1)*m < X i) ∪ B := by
    intro i hi
    obtain ⟨a,h⟩ := mem_filter.mp hi
    rcases lt_or_ge (2^(k+1)*m) (X i) with p|p
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨a,p⟩))
    exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨a,p,h⟩))
  unfold hot above
  rw [sum_boole]
  exact ((card_le_card l).trans (card_union_le _ _)).trans (Nat.add_le_add_left c _)

def paid (m k b t : ℕ) (X : ℕ → ℕ) (i : ℕ) :=
  if X i ∈ pool k b t (2^(k+1)*m) then 1 else 0

theorem paid_bound (v : Set.InjOn X (range n)) (m k b t : ℕ) :
    ∑ i ∈ range n, paid m k b t X i ≤ (pool k b t (2^(k+1)*m)).card := by
  unfold paid
  rw [sum_boole]
  exact card_le_card_of_injOn X (fun i hi => (mem_filter.mp hi).2)
    (v.mono (filter_subset _ _))

theorem cycle_count (r : Run X T) (p : 10000 ≤ m) (h : ∀ i, m ≤ X i)
    (v : Set.InjOn X (range n)) (q : Function.Periodic X n) (k : ℕ) (u : t ≤ b) :
    (t+1)*n ≤ (b+1)*(above m k X n+2^(k+1)*b+(pool k b t (2^(k+1)*m)).card) := by
  let f := fun i => hot m k b (X i)
  have l (i : ℕ) : f i ≤ 1 := by unfold f hot; split <;> omega
  have d (i : ℕ) (y : f i = 0) (s : mass f i (b+1) < t+1) :
      1 ≤ paid m k b t X i := by
    have a := in_pool r p (fun j _ => h (i+j)) y (Nat.le_of_lt_succ s)
    rw [paid,ite_eq_left a]
  have e : Function.Periodic f n := by intro i; unfold f; rw [q i]
  have w : Function.Periodic (paid m k b t X) n := by intro i; unfold paid; rw [q i]
  exact (cyclic l (Nat.succ_le_succ u) d e w).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add (strip r v _ _ _) (paid_bound v _ _ _ _)))

theorem segment_count (r : Run X T) (p : 10000 ≤ m) (h : ∀ i < n, m ≤ X i)
    (v : Set.InjOn X (range n)) (k : ℕ) (u : t ≤ b) (w : b ≤ n) :
    (t+1)*(n-b) ≤ (b+1)*(above m k X n+2^(k+1)*b+((pool k b t (2^(k+1)*m)).card+b)) := by
  let f := fun i => hot m k b (X i)
  let g := fun i => paid m k b t X i + if n ≤ i+b then 1 else 0
  have l (i : ℕ) : f i ≤ 1 := by unfold f hot; split <;> omega
  have d (i : ℕ) (_ : i < n) (y : f i = 0) (s : mass f i (b+1) < t+1) : 1 ≤ g i := by
    unfold g
    split
    · omega
    rename_i z
    have a := in_pool r p (fun j hj => h (i+j) (by omega)) y (Nat.le_of_lt_succ s)
    rw [paid,ite_eq_left a,add_zero]
  have x : ((range n).filter fun i => n ≤ i+b).card ≤ (range b).card := by
    apply card_le_card_of_injOn (fun i => n-1-i)
    · intro i hi
      obtain ⟨a,e⟩ := mem_filter.mp hi
      exact mem_range.mpr (by dsimp only; have := mem_range.mp a; omega)
    intro i hi j hj e
    have a := mem_range.mp (mem_filter.mp hi).1
    have c := mem_range.mp (mem_filter.mp hj).1
    dsimp only at e
    omega
  rw [card_range] at x
  have g₀ : ∑ i ∈ range n, g i ≤ (pool k b t (2^(k+1)*m)).card+b := by
    unfold g
    rw [sum_add_distrib,sum_boole]
    exact Nat.add_le_add (paid_bound v _ _ _ _) x
  exact (segment l (Nat.succ_le_succ u) d (by omega : n-b+(b+1) ≤ n+1)).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add (strip r v _ _ _) g₀))

def allowance (k b C t : ℕ) (z : ℝ) : ℝ :=
  cells k b*(ratio z^rises b*C)/((1-4*z)*z^t)

theorem allowance_bound (c : bound k b (2^(k+1)*m) C) (t : ℕ)
    (l : 0 < z) (u : 4*z < 1) :
    ((pool k b t (2^(k+1)*m)).card:ℝ) ≤ allowance k b C t z := by
  have a : 0 < 1-4*z := by linarith only [u]
  rw [allowance,le_div_iff₀ (by positivity),mul_comm]
  exact pool_bound c t l.le u

theorem cycle_population (r : Run X T) (p : 10000 ≤ m) (h : ∀ i, m ≤ X i)
    (v : Set.InjOn X (range n)) (q : Function.Periodic X n) (u : t ≤ b)
    (c : bound k b (2^(k+1)*m) C) (l : 0 < z) (a : 4*z < 1) :
    (t+1:ℝ)*n ≤ (b+1:ℝ)*(above m k X n+2^(k+1)*(b:ℝ)+allowance k b C t z) := by
  have d := Nat.cast_le (α:=ℝ) |>.mpr (cycle_count r p h v q k u)
  push_cast at d
  exact d.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (allowance_bound c t l a)) (by positivity))

theorem segment_population (r : Run X T) (p : 10000 ≤ m) (h : ∀ i < n, m ≤ X i)
    (v : Set.InjOn X (range n)) (u : t ≤ b) (w : b ≤ n)
    (c : bound k b (2^(k+1)*m) C) (l : 0 < z) (a : 4*z < 1) :
    (t+1:ℝ)*((n:ℝ)-b) ≤ (b+1:ℝ)*
      (above m k X n+2^(k+1)*(b:ℝ)+(allowance k b C t z+b)) := by
  have d := Nat.cast_le (α:=ℝ) |>.mpr (segment_count r p h v k u w)
  rw [Nat.cast_mul,Nat.cast_sub w] at d
  push_cast at d
  exact d.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (add_le_add (allowance_bound c t l a) le_rfl)) (by positivity))

end
end ConjectureLab.Collatz.Returns.Excursion
