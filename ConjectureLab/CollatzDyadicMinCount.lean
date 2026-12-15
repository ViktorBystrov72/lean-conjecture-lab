module

public import ConjectureLab.CollatzDyadicMinClasses
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting surviving odd inputs over a complete binary period
-/

@[expose] public section
namespace ConjectureLab.Collatz.DyadicMin

open Finset Filter Partners Frontier Savings Spectrum
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


open SlopeLaw

def survivors (d n : ℕ) := (range n).filter fun x => ¬2 ∣ x ∧ ¬Drop d x

theorem mem_survivors : x ∈ survivors d n ↔ x < n ∧ ¬2 ∣ x ∧ ¬Drop d x := by
  rw [survivors,mem_filter,mem_range]

theorem term_lt (h : 0 < d) (u : v ∈ units d) (b : 4*d ≤ k) :
    term d v i < 2^(k+1) ↔ i < 2^(k-clock d v) := by
  have a := code_bounds h u
  have e : 2^(k+1) = 2^(k-clock d v) * 2^(clock d v+1) := by
    rw [← pow_add,show k-clock d v+(clock d v+1)=k+1 by omega]
  rw [e,← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),term,
    Nat.mul_add_div (Nat.two_pow_pos _),Nat.div_eq_of_lt a.2.2,add_zero]

theorem period_count (h : 0 < d) (b : 4*d ≤ k) :
    (survivors d (2^(k+1))).card = ∑ v ∈ units d, 2^(k-clock d v) := by
  let f (v : ℕ) := range (2^(k-clock d v))
  have z : ((units d).sigma f).card = ∑ v ∈ units d, 2^(k-clock d v) := by
    simp [card_sigma,f]
  rw [← z,eq_comm]
  apply card_bij (fun p _ => term d p.1 p.2)
  · rintro ⟨v,i⟩ a
    obtain ⟨u,l⟩ := mem_sigma.mp a
    exact mem_survivors.mpr ⟨(term_lt h u b).mpr (mem_range.mp l),term_nodrop h u i⟩
  · rintro ⟨v,i⟩ a ⟨w,j⟩ c e
    obtain ⟨rfl,rfl⟩ := disjoint h (mem_sigma.mp a).1 (mem_sigma.mp c).1 e
    rfl
  intro x a
  obtain ⟨l,c⟩ := mem_survivors.mp a
  obtain ⟨v,u,i,rfl⟩ := (classes h).mp c
  exact ⟨⟨v,i⟩,mem_sigma.mpr ⟨u,mem_range.mpr ((term_lt h u b).mp l)⟩,rfl⟩

/-- Probability conditional on an odd input. -/
def density (d : ℕ) : ℝ := ∑ v ∈ units d, 1/(2:ℝ)^(clock d v)

theorem probability (h : 0 < d) (b : 4*d ≤ k) :
    ((survivors d (2^(k+1))).card : ℝ) = 2^k * density d := by
  rw [period_count h b,Nat.cast_sum,density,mul_sum]
  refine sum_congr rfl fun v u => ?_
  have l := (code_bounds h u).2.1.trans b
  rw [mul_one_div,eq_div_iff (by positivity)]
  exact_mod_cast Nat.pow_sub_mul_pow 2 l

end
end ConjectureLab.Collatz.DyadicMin
