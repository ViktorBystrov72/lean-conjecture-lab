module

public import ConjectureLab.CollatzSlopeCubic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The excess time in one fiber of a binary block

Weight a start by the square root of the time penalty relative
to the fastest way to the same endpoint. In each fiber use the
normalized offset to absorb this weight except for a bounded
number of starts.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace MixedSlopes
open Finset

noncomputable section

open SlopeLaw InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

def fiber (d t y : ℕ) := (starts d t).filter fun x => orbit shortcut t x = y

open Classical in
theorem fiber_bound (d t y m : ℕ) :
    ((fiber d t y).filter fun x => error t x < (m:ℝ)).card ≤ m := by
  classical
  conv_rhs => rw [← card_range m]
  apply card_le_card_of_injOn (fun x => x%m)
  · intro x h
    have a := (error_nonneg _ _).trans_lt (mem_filter.mp h).2
    exact mem_range.mpr (Nat.mod_lt _ (Nat.cast_pos (α := ℝ) |>.mp a))
  intro x hx z hz e
  obtain ⟨f,b⟩ := mem_filter.mp hx
  obtain ⟨g,c⟩ := mem_filter.mp hz
  obtain ⟨p,v⟩ := mem_filter.mp f
  obtain ⟨q,w⟩ := mem_filter.mp g
  have h := same_end p q (v.trans w.symm)
  have l : x < z+m := by
    exact_mod_cast (by linarith only [h,c,error_nonneg t x] : (x : ℝ) < z+m)
  have r : z < x+m := by
    exact_mod_cast (by linarith only [h,b,error_nonneg t z] : (z : ℝ) < x+m)
  have mod : x ≡ z [MOD m] := e
  exact mod.eq_of_abs_lt (abs_lt.mpr ⟨by omega,by omega⟩)

def factor (t c : ℕ) : ℝ := Real.sqrt ((2:ℝ)^(t-c))

theorem factor_pos (t c : ℕ) : 0 < factor t c := by unfold factor; positivity

theorem factor_small (t c : ℕ) :
    (2:ℝ)^(t-c)*factor t c ≤ 3^(t-c) := by
  apply (sq_le_sq₀ (by unfold factor; positivity) (by positivity)).mp
  rw [mul_pow,factor,Real.sq_sqrt (by positivity),
    ← pow_mul,Nat.mul_comm (t-c),pow_mul,← mul_pow,
    ← pow_mul (3:ℝ),Nat.mul_comm (t-c),pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem fiber_sum (d t y c : ℕ) :
    ∑ _ ∈ fiber d t y, factor t c ≤
      (∑ x ∈ fiber d t y, Real.sqrt (error t x)) + 3^(t-c) := by
  classical
  have h (x : ℕ) (_ : x ∈ fiber d t y) :
      factor t c ≤ Real.sqrt (error t x) +
        (if error t x < ((2^(t-c) : ℕ) : ℝ) then factor t c else 0) := by
    split
    · exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
    · rename_i e
      rw [add_zero]
      apply Real.sqrt_le_sqrt
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using le_of_not_gt e
  have s := sum_le_sum h
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at s
  rw [sum_const,nsmul_eq_mul]
  refine s.trans (add_le_add le_rfl ?_)
  apply le_trans _ (factor_small t c)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast fiber_bound d t y (2^(t-c)))
    (factor_pos _ _).le

def bill (t c : ℕ) : ℝ := if c ≤ t then 3^(t-c) else 0

def fees (d t : ℕ) : ℝ :=
  ∑ x ∈ starts d t, factor t (cost d (orbit shortcut t x))

theorem fees_le (pos : 0 < d) (t : ℕ) :
    fees d t ≤ roots d t + ∑ y ∈ units d, bill t (cost d y) := by
  have inside (x) (a : x ∈ starts d t) : orbit shortcut t x ∈ units d :=
    (mem_filter.mp (ends pos a)).1
  rw [fees,roots,← sum_fiberwise_of_maps_to inside,← sum_fiberwise_of_maps_to inside
    (fun x => Real.sqrt (error t x)),← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  change (∑ x ∈ fiber d t y, factor t (cost d (orbit shortcut t x))) ≤
    (∑ x ∈ fiber d t y, Real.sqrt (error t x)) + _
  by_cases p : cost d y ≤ t
  · rw [bill,ite_eq_left p]
    apply le_trans _ (fiber_sum d t y (cost d y))
    exact le_of_eq (sum_congr rfl fun x h => by rw [(mem_filter.mp h).2])
  · have h : fiber d t y = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x a
      obtain ⟨u,v⟩ := mem_filter.mp a
      exact p (cost_le (show Partners.Path t d x y from ⟨v,(mem_filter.mp u).2⟩))
    simp [h,bill,p]

end
end MixedSlopes
end ConjectureLab.Collatz
