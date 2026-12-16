module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Octave levels with a prescribed list of allowed increases

An entry r allows the next level to be any integer from 0 to e+r.
The theorem weighted_sum is the coefficient identity for the generating
function with a terminal weight, after division by one minus the variable.
It holds for arbitrary nonnegative increments and initial levels.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Octave

open Finset

def profiles (e : ℕ) : List ℕ → Finset (List ℕ)
  | [] => {[]}
  | r :: rs => (range (e+r+1)).biUnion fun j =>
      (profiles j rs).image (List.cons j)

def highs : List ℕ → ℕ
  | [] => 0
  | j :: w => (if j = 0 then 0 else 1) + highs w

def terminal (e : ℕ) : List ℕ → ℕ
  | [] => e
  | j :: w => terminal j w

def weight (e h : ℕ) (w : List ℕ) : ℕ :=
  if highs w ≤ h then (terminal e w + (h - highs w)).choose (h - highs w)
  else 0

def sparse (e h : ℕ) (rs : List ℕ) : Finset (List ℕ) :=
  (profiles e rs).filter fun w => highs w ≤ h

theorem mem_profiles {e r j : ℕ} {w rs : List ℕ} :
    j :: w ∈ profiles e (r :: rs) ↔ j ≤ e+r ∧ w ∈ profiles j rs := by
  simp [profiles, Nat.lt_succ_iff]

theorem weight_zero (e h : ℕ) (w : List ℕ) :
    weight e h (0 :: w) = weight 0 h w := by
  simp [weight,highs,terminal]

theorem weight_over (e j : ℕ) (w : List ℕ) :
    weight e 0 ((j+1) :: w) = 0 := by
  simp [weight,highs]

theorem weight_pos (e j h : ℕ) (w : List ℕ) :
    weight e (h+1) ((j+1) :: w) = weight (j+1) h w := by
  simp only [weight,highs,terminal, Nat.succ_ne_zero, ite_false,
    show 1+highs w ≤ h+1 ↔ highs w ≤ h by omega,
    show h+1-(1+highs w) = h-highs w by omega]

private theorem merge (e m h : ℕ) (rs : List ℕ)
    (ih : ∀ j k : ℕ, ∑ w ∈ profiles j rs, weight j k w =
      (j+rs.sum+k).choose k) :
    ∑ j ∈ range (m+1), ∑ w ∈ profiles j rs, weight e h (j :: w) =
      (m+rs.sum+h).choose h := by
  induction m with
  | zero => simpa only [zero_add,sum_range_one,weight_zero] using ih 0 h
  | succ m prev =>
    rw [sum_range_succ,prev]
    cases h with
    | zero => simp [weight_over]
    | succ h =>
      simp only [weight_pos,ih]
      rw [show m+1+rs.sum+(h+1) = (m+rs.sum+(h+1))+1 by omega,
        Nat.choose_succ_succ',show m+1+rs.sum+h=m+rs.sum+(h+1) by omega,
        Nat.add_comm]

theorem weighted_sum (e h : ℕ) (rs : List ℕ) :
    ∑ w ∈ profiles e rs, weight e h w = (e+rs.sum+h).choose h := by
  induction rs generalizing e h with
  | nil => simp [profiles,weight,highs,terminal]
  | cons r rs ih =>
    have d : (↑(range (e+r+1)) : Set ℕ).PairwiseDisjoint
        (fun j => (profiles j rs).image (List.cons j)) := by
      intro i _ j _ a
      apply disjoint_left.mpr
      intro w wi wj
      obtain ⟨u,_,rfl⟩ := mem_image.mp wi
      obtain ⟨v,_,f⟩ := mem_image.mp wj
      exact a (List.cons.inj f).1.symm
    rw [profiles,sum_biUnion d,List.sum_cons,← Nat.add_assoc]
    refine Eq.trans ?_ (merge e (e+r) h rs ih)
    refine sum_congr rfl (fun j _ => sum_image ?_)
    intro u _ v _ eq
    exact (List.cons.inj eq).2

theorem sparse_card (e h : ℕ) (rs : List ℕ) :
    (sparse e h rs).card ≤ (e+rs.sum+h).choose h := by
  rw [← weighted_sum,card_eq_sum_ones,sparse,sum_filter]
  refine sum_le_sum (fun w _ => ?_)
  by_cases l : highs w ≤ h
  · rw [ite_eq_left l,weight,ite_eq_left l]
    exact Nat.choose_pos (Nat.le_add_left _ _)
  rw [ite_eq_right l]
  exact Nat.zero_le _

theorem sparse_card_le (e h k : ℕ) (rs : List ℕ) (p : e+rs.sum ≤ k) :
    (sparse e h rs).card ≤ (k+h).choose h :=
  (sparse_card e h rs).trans (Nat.choose_le_choose h (Nat.add_le_add_right p h))

end ConjectureLab.Collatz.Returns.Octave
