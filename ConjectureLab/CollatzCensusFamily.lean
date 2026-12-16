module

public import ConjectureLab.CollatzExcursionPopulation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# One located count for many cycles

Choose one lap starting at each minimum in a finite family.
Different minima give disjoint odd input sets, so the located source
bound is needed just once, even when the minima and periods vary.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Excursion

noncomputable section
open Finset

variable {X T Z U : ℕ → ℕ} {m n b k t Y C i j : ℕ} {z : ℝ}

private theorem coincident (r : Run X T) (s : Run Z U) (e : X 0 = Z 0) (a : ℕ) :
    X a = Z a := by
  have v := run_cylinder s a
  rw [← e] at v
  have q := (unique_word ⟨r.zero,fun _ _ => r.inc (Nat.lt_succ_self _)⟩
    (run_cylinder r a) ⟨s.zero,fun _ _ => s.inc (Nat.lt_succ_self _)⟩ v le_rfl).1
  have f := (r.follow a).1
  rwa [q,e,(s.follow a).1,eq_comm] at f

private theorem common_minimum (r : Run X T) (s : Run Z U) (p : Function.Periodic X n)
    (l : ∀ j, Z 0 ≤ Z j) (u : i < n) (e : X i = Z j) :
    Z 0 ≤ X 0 := by
  have a := coincident (r.shift i) (s.shift j) (by simpa only [add_zero] using e) (n-i)
  change X (i+(n-i)) = Z (j+(n-i)) at a
  rw [Nat.add_sub_of_le u.le] at a
  have f : X n = X 0 := by simpa using p 0
  rw [← f,a]
  exact l _

/-- Each index of the family is the minimum of its lap. -/
structure Family (S : Finset ℕ) (N : ℕ → ℕ) (A D : ℕ → ℕ → ℕ) : Prop where
  run : ∀ m ∈ S, Run (A m) (D m)
  start : ∀ m ∈ S, A m 0 = m
  floor : ∀ m ∈ S, ∀ i, m ≤ A m i
  simple : ∀ m ∈ S, Set.InjOn (A m) (range (N m))
  period : ∀ m ∈ S, Function.Periodic (A m) (N m)

variable {S : Finset ℕ} {N : ℕ → ℕ} {A D : ℕ → ℕ → ℕ}

theorem Family.separate (F : Family S N A D) :
    (S:Set ℕ).PairwiseDisjoint (fun m => (range (N m)).image (A m)) := by
  intro m hm n hn h
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,e⟩ := mem_image.mp hy
  have a := common_minimum (F.run m hm) (F.run n hn) (F.period m hm)
    (fun i => by rw [F.start n hn]; exact F.floor n hn i) (mem_range.mp hi) e.symm
  have d := common_minimum (F.run n hn) (F.run m hm) (F.period n hn)
    (fun i => by rw [F.start m hm]; exact F.floor m hm i) (mem_range.mp hj) e
  rw [F.start m hm,F.start n hn] at a d
  exact h (Nat.le_antisymm d a)

theorem pool_mono {x y : ℕ} (u : x ≤ y) : pool k b t x ⊆ pool k b t y := by
  classical
  intro a ha
  obtain ⟨p,c,q,w⟩ := mem_filter.mp ha
  have d := range_mono u p
  exact mem_filter.mpr ⟨d,c,q,mem_filter.mpr ⟨d,(mem_filter.mp w).2⟩⟩

private def entries (m k b t n : ℕ) (X : ℕ → ℕ) :=
  ((range n).filter fun i => X i ∈ pool k b t (2^(k+1)*m)).image X

private theorem count_entries (r : Run X T) (p : 10000 ≤ m) (h : ∀ i, m ≤ X i)
    (v : Set.InjOn X (range n)) (q : Function.Periodic X n) (k : ℕ) (u : t ≤ b) :
    (t+1)*n ≤ (b+1)*(above m k X n+2^(k+1)*b+(entries m k b t n X).card) := by
  let f := fun i => hot m k b (X i)
  have l (i : ℕ) : f i ≤ 1 := by unfold f hot; split <;> omega
  have d (i : ℕ) (y : f i = 0) (s : mass f i (b+1) < t+1) :
      1 ≤ paid m k b t X i := by
    have a := in_pool r p (fun j _ => h (i+j)) y (Nat.le_of_lt_succ s)
    rw [paid,ite_eq_left a]
  have e : Function.Periodic f n := by intro i; unfold f; rw [q i]
  have w : Function.Periodic (paid m k b t X) n := by intro i; unfold paid; rw [q i]
  have c : ∑ i ∈ range n, paid m k b t X i = (entries m k b t n X).card := by
    unfold paid entries
    rw [sum_boole,card_image_of_injOn (v.mono (filter_subset _ _)),Nat.cast_id]
  exact (cyclic l (Nat.succ_le_succ u) d e w).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add (strip r v _ _ _) c.le))

private theorem Family.entries_bound (F : Family S N A D)
    (y : ∀ m ∈ S, 2^(k+1)*m ≤ Y) (b t : ℕ) :
    ∑ m ∈ S, (entries m k b t (N m) (A m)).card ≤ (pool k b t Y).card := by
  have sep : (S:Set ℕ).PairwiseDisjoint (fun m => entries m k b t (N m) (A m)) := by
    intro m hm n hn h
    exact (F.separate hm hn h).mono (image_mono _ (filter_subset _ _)) (image_mono _ (filter_subset _ _))
  rw [← card_biUnion sep]
  apply card_le_card
  intro x hx
  obtain ⟨m,hm,h⟩ := mem_biUnion.mp hx
  obtain ⟨i,v,rfl⟩ := mem_image.mp h
  exact pool_mono (y m hm) (mem_filter.mp v).2

theorem Family.count (F : Family S N A D)
    (p : ∀ m ∈ S, 10000 ≤ m) (y : ∀ m ∈ S, 2^(k+1)*m ≤ Y) (u : t ≤ b) :
    (t+1)*(∑ m ∈ S, N m) ≤ (b+1)*((∑ m ∈ S, above m k (A m) (N m))+
      S.card*(2^(k+1)*b)+(pool k b t Y).card) := by
  have e := sum_le_sum (s:=S) (fun m hm =>
    count_entries (F.run m hm) (p m hm) (F.floor m hm) (F.simple m hm) (F.period m hm) k u)
  rw [← mul_sum,← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul] at e
  exact e.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (F.entries_bound y b t) _))

/-- The final allowance occurs only once, independently of the
number of minima, periods or different slopes represented in S. -/
theorem Family.population (F : Family S N A D)
    (p : ∀ m ∈ S, 10000 ≤ m) (y : ∀ m ∈ S, 2^(k+1)*m ≤ Y) (u : t ≤ b)
    (c : bound k b Y C) (l : 0 < z) (a : 4*z < 1) :
    (t+1:ℝ)*(∑ m ∈ S, (N m:ℝ)) ≤ (b+1:ℝ)*((∑ m ∈ S, (above m k (A m) (N m):ℝ))+
      (S.card:ℝ)*(2^(k+1)*(b:ℝ))+allowance k b C t z) := by
  have d := Nat.cast_le (α:=ℝ) |>.mpr (F.count p y u)
  push_cast at d
  have h : ((pool k b t Y).card:ℝ) ≤ allowance k b C t z := by
    have a₀ : 0 < 1-4*z := by linarith only [a]
    rw [allowance,le_div_iff₀ (by positivity),mul_comm]
    exact pool_bound c t l.le a
  exact d.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (by positivity))

end
end ConjectureLab.Collatz.Returns.Excursion
