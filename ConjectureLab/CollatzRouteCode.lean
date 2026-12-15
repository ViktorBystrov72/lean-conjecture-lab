module

public import ConjectureLab.CollatzRouteReverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite code for a prefix of the carry sequence
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

def extend (t : ℕ) (s : Finset (List ℤ)) :=
  (range (2^t) ×ˢ words alphabet t ×ˢ s).image
    (fun p => List.replicate p.1 0 ++ p.2.1 ++ p.2.2)

theorem extend_size (t : ℕ) (s : Finset (List ℤ)) :
    #(extend t s) ≤ (2^167)^t * #s := by
  apply card_image_le.trans
  rw [card_product,card_product,card_range,card_words,← mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (by rw [show (2:ℕ)^167 = 2*2^166 by rfl]; exact Nat.mul_le_mul_left _ alphabet_size) _)

def codes : ℕ → Finset (List ℤ)
  | 0 => {[]}
  | d+1 => (range (d+1)).biUnion fun i => extend (i+1) (codes (d-i))
termination_by d => d
decreasing_by omega

variable {d : ℕ} {e f : List ℤ}

theorem prepend (hp : 0 < t) (hj : j < 2^t) (he : e ∈ words alphabet t)
    (hf : f ∈ codes d) :
    List.replicate j 0 ++ e ++ f ∈ codes (t+d) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [Nat.succ_add,codes]
  apply mem_biUnion.mpr
  refine ⟨i,mem_range.mpr (by omega),?_⟩
  rw [Nat.add_sub_cancel_left,extend]
  refine mem_image.mpr ⟨(j,e,f),?_,rfl⟩
  simp only [mem_product,mem_range]
  simp only [mem_words, Nat.succ_eq_add_one] at he ⊢
  exact ⟨hj,he,hf⟩

theorem binary_sum (a d : ℕ) :
    (∑ i ∈ range (d+1), a^(i+1)*(2*a)^(d-i)) ≤ (2*a)^(d+1) := by
  induction d with
  | zero => simp; omega
  | succ d ih =>
    rw [sum_range_succ']
    have h : (∑ i ∈ range (d+1), a^(i+1+1)*(2*a)^(d+1-(i+1))) =
        a*∑ i ∈ range (d+1), a^(i+1)*(2*a)^(d-i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [Nat.succ_sub_succ_eq_sub,pow_succ',mul_assoc]
    rw [h,Nat.sub_zero,pow_one,pow_succ _ (d+1)]
    linarith only [Nat.mul_le_mul_left a ih]

theorem code_bound (d : ℕ) : #(codes d) ≤ (2^168)^d := by
  induction d using Nat.caseStrongRecOn with
  | zero => simp [codes]
  | ind d ih =>
    rw [codes,show (2:ℕ)^168 = 2*2^167 by rfl]
    apply card_biUnion_le.trans
    apply le_trans _ (binary_sum _ _)
    apply sum_le_sum
    intro i _
    exact (extend_size _ _).trans
      (Nat.mul_le_mul_left _ (ih (d-i) (Nat.sub_le _ _)))

end
end ConjectureLab.Collatz.Route
