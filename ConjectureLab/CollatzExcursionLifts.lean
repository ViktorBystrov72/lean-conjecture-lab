module

public import ConjectureLab.CollatzOctaveProfiles
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Keeping every terminal lift after clipping

An excess profile with final height h costs a factor 2^h. For sparse
profiles this changes the upper bound on the generating sum by a
bounded factor. The result holds for every schedule of zeros and ones.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Excursion

noncomputable section
open Finset Octave

variable {z : ℝ} {r : ℕ} {rs : List ℕ}

def stepWeight (z : ℝ) (j : ℕ) := if j = 0 then 1 else z

def lifts (z : ℝ) (e : ℕ) (rs : List ℕ) : ℝ :=
  ∑ w ∈ profiles e rs, z^highs w * 2^terminal e w

theorem lifts_cons (z : ℝ) (e r : ℕ) (rs : List ℕ) :
    lifts z e (r :: rs) =
      ∑ j ∈ range (e+r+1), stepWeight z j * lifts z j rs := by
  have d : (↑(range (e+r+1)) : Set ℕ).PairwiseDisjoint
      (fun j => (profiles j rs).image (List.cons j)) := by
    intro i _ j _ a
    apply disjoint_left.mpr
    intro w wi wj
    obtain ⟨u,_,rfl⟩ := mem_image.mp wi
    obtain ⟨v,_,f⟩ := mem_image.mp wj
    exact a (List.cons.inj f).1.symm
  rw [lifts,profiles,sum_biUnion d]
  apply sum_congr rfl
  intro j _
  have i : Set.InjOn (List.cons j) ↑(profiles j rs) := by
    intro a _ b _ eq
    exact (List.cons.inj eq).2
  rw [sum_image i,lifts,mul_sum]
  apply sum_congr rfl
  intro w _
  rw [highs,terminal,pow_add,mul_assoc]
  by_cases c : j = 0 <;> simp [c,stepWeight]

def ratio (z : ℝ) := (1-z)⁻¹

theorem ratio_ge (l : 0 ≤ z) (u : z < 1) : 1 ≤ ratio z := by
  unfold ratio
  rw [← one_div,le_div_iff₀ (by linarith only [u])]
  linarith only [l]

theorem weight_ratio (u : z < 1) (m : ℕ) :
    ∑ j ∈ range (m+1), stepWeight z j * ratio z^j = ratio z^m := by
  induction m with
  | zero => simp [stepWeight]
  | succ m ih =>
    rw [sum_range_succ,ih,stepWeight,ite_eq_right (Nat.succ_ne_zero _),pow_succ]
    have e : (1-z)*ratio z = 1 := mul_inv_cancel₀ (by linarith only [u])
    linarith only [congrArg (fun x => ratio z^m*x) e]

theorem weight_two (l : 0 ≤ z) (m : ℕ) :
    ∑ j ∈ range (m+1), stepWeight z j * 2^j ≤ 1 + 2*z*2^m := by
  induction m with
  | zero => simp [stepWeight,l]
  | succ m ih =>
    rw [sum_range_succ,stepWeight,ite_eq_right (Nat.succ_ne_zero _),pow_succ]
    linarith only [ih]

private theorem propagate {C D : ℝ} (l : 0 ≤ z) (u : z < 1) (p : r ≤ 1)
    (d : 0 ≤ D) (ih : ∀ e, lifts z e rs ≤ C*ratio z^(e+rs.sum)+D*2^e) (e : ℕ) :
    lifts z e (r::rs) ≤ (C+D)*ratio z^(e+(r::rs).sum)+(4*z*D)*2^e := by
  have a (j : ℕ) (_ : j ∈ range (e+r+1)) :
      stepWeight z j * lifts z j rs ≤
        C*ratio z^rs.sum * (stepWeight z j * ratio z^j) +
        D*(stepWeight z j * 2^j) := by
    have v : 0 ≤ stepWeight z j := by unfold stepWeight; split <;> linarith only [l]
    have f := mul_le_mul_of_nonneg_left (ih j) v
    rw [pow_add] at f
    linarith only [f]
  have b := sum_le_sum a
  rw [← lifts_cons,sum_add_distrib,← mul_sum,← mul_sum,weight_ratio u,
    mul_assoc C,← pow_add] at b
  have w : 2*z*2^(e+r) ≤ 4*z*2^e := by
    rcases Nat.eq_zero_or_pos r with k|k
    · rw [k,add_zero]
      linarith only [show 0 ≤ z*2^e by positivity]
    rw [show r=1 by omega,pow_succ]
    exact le_of_eq (by ring)
  have h := (weight_two l (e+r)).trans (add_le_add (le_refl _) w)
  have t : 1 ≤ ratio z^(rs.sum+(e+r)) := one_le_pow₀ (ratio_ge l u)
  rw [List.sum_cons,show e+(r+rs.sum)=rs.sum+(e+r) by omega]
  linarith only [b,mul_le_mul_of_nonneg_left h d,mul_le_mul_of_nonneg_left t d]

theorem lifts_bound (l : 0 ≤ z) (u : 4*z < 1)
    (p : ∀ r ∈ rs, r ≤ 1) :
    (1-4*z)*lifts z 0 rs ≤ ratio z^rs.sum := by
  have x : z < 1 := by linarith only [l,u]
  have a (s : List ℕ) (b : ∀ r ∈ s, r ≤ 1) :
      ∃ C D : ℝ, 0 ≤ D ∧ (1-4*z)*C+D ≤ 1 ∧
      ∀ e, lifts z e s ≤ C*ratio z^(e+s.sum)+D*2^e := by
    induction s with
    | nil =>
      refine ⟨0,1,by norm_num,by norm_num,fun e => ?_⟩
      simp [lifts,profiles,highs,terminal]
    | cons r s ih =>
      obtain ⟨C,D,d,v,f⟩ := ih (fun k h => b k (List.mem_cons_of_mem _ h))
      exact ⟨C+D,4*z*D,by positivity,by linarith only [v],
        propagate l x (b r List.mem_cons_self) d f⟩
  obtain ⟨C,D,d,v,f⟩ := a rs p
  have h := f 0
  rw [zero_add,pow_zero,mul_one] at h
  have b := one_le_pow₀ (n:=rs.sum) (ratio_ge l x)
  have e : 0 ≤ ratio z^rs.sum := by linarith only [b]
  have g := mul_le_mul_of_nonneg_left h (by linarith only [u] : 0 ≤ 1-4*z)
  linarith only [g,mul_le_mul_of_nonneg_right v e,mul_le_mul_of_nonneg_left b d,
    show 0 ≤ z*D by positivity]

theorem sparse_lifts (l : 0 ≤ z) (u : 4*z < 1)
    (p : ∀ r ∈ rs, r ≤ 1) (t : ℕ) :
    (1-4*z)*z^t * (∑ w ∈ sparse 0 t rs, (2:ℝ)^terminal 0 w) ≤ ratio z^rs.sum := by
  have x : z ≤ 1 := by linarith only [l,u]
  rw [mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith only [u] : 0 ≤ 1-4*z))
    (lifts_bound l u p)
  rw [lifts,sparse,mul_sum,sum_filter]
  apply sum_le_sum
  intro w _
  split
  · rename_i h
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one l x h) (by positivity)
  positivity

end
end ConjectureLab.Collatz.Returns.Excursion
