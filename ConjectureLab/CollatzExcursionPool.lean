module

public import ConjectureLab.CollatzExcursionHeights
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Combining all phases in a physical band

One representative schedule per stamp is sufficient. The source
bound must be uniform in phase and interval location.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Excursion

noncomputable section
open Finset

variable {Y C k b t m n i : ℕ} {z : ℝ} {X T : ℕ → ℕ}

def pool (k b t Y : ℕ) : Finset ℕ := by
  classical
  exact (range Y).filter fun x =>
    ∃ a, phase k a ∧ x ∈ accepted (line a) k b t Y 0

def labelled (k b t Y j : ℕ) : Finset ℕ := by
  classical
  exact (range Y).filter fun x =>
    ∃ a, phase k a ∧ stamp a b = j ∧ x ∈ accepted (line a) k b t Y 0

def bound (k b Y C : ℕ) : Prop :=
  ∀ a, phase k a → ∀ d, (located (line a) k b Y d).card ≤ C

theorem labelled_bound (c : bound k b Y C) (t j : ℕ) (l : 0 ≤ z) (u : 4*z < 1) :
    (1-4*z)*z^t*(labelled k b t Y j).card ≤ ratio z^rises b*C := by
  classical
  have p := ratio_ge l (by linarith only [l,u])
  by_cases e : (labelled k b t Y j).Nonempty
  · obtain ⟨x,h⟩ := e
    obtain ⟨_,a,v,f,_⟩ := mem_filter.mp h
    have d : labelled k b t Y j ⊆ accepted (line a) k b t Y 0 := by
      intro y hy
      obtain ⟨_,a',v',f',q⟩ := mem_filter.mp hy
      exact same_sources v' v (f'.trans f.symm) q
    have s := sparse_transfer (line_schedule v b) (c a v) 0 t l u
    have r : 0 ≤ 1-4*z := by linarith only [u]
    exact ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card d))
      (by positivity : 0 ≤ (1-4*z)*z^t)).trans s).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ p (permit_sum v b)) (Nat.cast_nonneg _))
  rw [not_nonempty_iff_eq_empty.mp e,card_empty,Nat.cast_zero,mul_zero]
  exact mul_nonneg (pow_nonneg (by linarith only [p]) _) (Nat.cast_nonneg _)

theorem pool_bound (c : bound k b Y C) (t : ℕ) (l : 0 ≤ z) (u : 4*z < 1) :
    (1-4*z)*z^t*(pool k b t Y).card ≤ cells k b*(ratio z^rises b*C) := by
  classical
  have h : pool k b t Y ⊆ (range (cells k b)).biUnion (labelled k b t Y) := by
    intro x hx
    obtain ⟨v,a,p,f⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨stamp a b,mem_range.mpr (stamp_lt p b),mem_filter.mpr ⟨v,a,p,rfl,f⟩⟩
  have d : ((pool k b t Y).card:ℝ) ≤
      ∑ j ∈ range (cells k b), ((labelled k b t Y j).card:ℝ) := by
    exact_mod_cast (card_le_card h).trans card_biUnion_le
  have e : 0 ≤ 1-4*z := by linarith only [u]
  have s := mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ (1-4*z)*z^t)
  rw [mul_sum] at s
  have f := s.trans (sum_le_sum (fun j _ => labelled_bound c t j l u))
  simpa only [sum_const,card_range,nsmul_eq_mul] using f

theorem in_pool (r : Run X T) (p : 10000 ≤ m)
    (h : ∀ j ≤ b, m ≤ X (i+j))
    (u : hot m k b (X i) = 0) (v : mass (fun j => hot m k b (X j)) i (b+1) ≤ t) :
    X i ∈ pool k b t (2^(k+1)*m) := by
  classical
  have d := counted (k:=k) (t:=t) (r.shift i) p h
    (by simpa only [add_zero] using u) (by simpa only [mass,zero_add] using v)
  simp only [add_zero] at d
  exact mem_filter.mpr ⟨(mem_filter.mp d.2).1,_,d⟩

end
end ConjectureLab.Collatz.Returns.Excursion
