module

public import ConjectureLab.CollatzDyadicMinMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform count on intervals of arbitrary position and length
-/

@[expose] public section
namespace ConjectureLab.Collatz.DyadicMin

open Finset Filter Partners Frontier Savings Spectrum
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


open SlopeLaw

/-- The interval includes m and excludes m+n. -/
def window (d m n : ℕ) := (Ico m (m+n)).filter fun x => ¬2 ∣ x ∧ ¬Drop d x

def slice (a p m n : ℕ) :=
  (range (n/p+1)).image fun i => p*((m+(p-a-1))/p+i)+a

theorem in_slice (l : a < p) (u : m ≤ p*i+a) (v : p*i+a < m+n) :
    p*i+a ∈ slice a p m n := by
  have pp : 0 < p := by omega
  let j := (m+(p-a-1))/p
  have b : j ≤ i := by
    apply Nat.le_of_lt_succ
    unfold j
    rw [Nat.div_lt_iff_lt_mul pp,Nat.succ_mul,mul_comm i]
    omega
  have c : m ≤ p*j+a := by
    have f := Nat.div_add_mod (m+(p-a-1)) p
    have g := Nat.mod_lt (m+(p-a-1)) pp
    unfold j
    omega
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le b
  refine mem_image.mpr ⟨r,mem_range.mpr (Nat.lt_succ_of_le ?_),?_⟩
  · rw [Nat.le_div_iff_mul_le pp,mul_comm]
    rw [e,mul_add] at v
    omega
  exact congrArg (fun k => p*k+a) e.symm

theorem window_count (h : 0 < d) (m n : ℕ) :
    (window d m n).card ≤ ∑ v ∈ units d, (n / 2^(clock d v+1) + 1) := by
  let f (v : ℕ) := slice (seed d v) (2^(clock d v+1)) m n
  have inc : window d m n ⊆ (units d).biUnion f := by
    intro x a
    obtain ⟨l,b⟩ := mem_filter.mp a
    obtain ⟨v,u,i,rfl⟩ := (classes h).mp b
    exact mem_biUnion.mpr ⟨v,u,in_slice (code_bounds h u).2.2
      (mem_Ico.mp l).1 (mem_Ico.mp l).2⟩
  refine (card_le_card inc).trans (card_biUnion_le.trans ?_)
  exact sum_le_sum fun _ _ => card_image_le.trans_eq (card_range _)

theorem window_bound (h : 0 < d) (m n : ℕ) :
    ((window d m n).card:ℝ) ≤ n/2 * density d + (units d).card := by
  have a := window_count h m n
  apply le_trans (Nat.cast_le.mpr a)
  rw [Nat.cast_sum,density,mul_sum]
  have e : ((units d).card:ℝ) = ∑ _v ∈ units d, (1:ℝ) := by simp
  rw [e,← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [Nat.cast_add,Nat.cast_one]
  refine add_le_add ?_ le_rfl
  have eq : (n:ℝ)/2 * (1/2^(clock d v)) = n/2^(clock d v+1) := by
    rw [pow_succ]
    ring
  rw [eq,le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self n (2^(clock d v+1))

end
end ConjectureLab.Collatz.DyadicMin
