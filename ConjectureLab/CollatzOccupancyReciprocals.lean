module

public import ConjectureLab.CollatzOccupancyEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The reciprocal sum on any finite set above a common floor

Split at twice the floor and use the envelope recursion
to retain summability over all choices of the floor.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Occupancy

noncomputable section

open Finset Filter Descent Real

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M H : ℕ} {S : Finset ℕ}
variable {δ K : ℝ}

def scale (k : ℕ) := weight k / damp^k

theorem scale_pos (k : ℕ) : 0 < scale k := div_pos (weight_pos k) (pow_pos damp_pos _)

theorem scale_eq (k : ℕ) : scale k = normal k * 2^k := by
  rw [scale,damp,div_pow,div_div_eq_mul_div,normal,div_mul_eq_mul_div]

theorem scale_step (k : ℕ) : scale k ≤ damp * scale (k+1) := by
  rw [scale,scale,pow_succ',← mul_div_assoc,mul_div_mul_left _ _ damp_pos.ne']
  exact div_le_div_of_nonneg_right (weight_mono (by omega)) (pow_nonneg damp_pos.le _)

variable {U : Set ℕ}

theorem Packed.slice (t : Packed U) (u : ↑S ⊆ U) (a : Inside (2^k) k S) :
    scale k * ∑ x ∈ S, 1/((x:ℝ)+1) ≤ majorant k := by
  have h (x : ℕ) (hx : x ∈ S) : (2:ℝ)^k * (1/((x:ℝ)+1)) ≤ 1 := by
    rw [← mul_div_assoc,mul_one,div_le_one (by positivity)]
    exact (show (2:ℝ)^k ≤ x by exact_mod_cast (a x hx).1).trans
      (le_add_of_nonneg_right zero_le_one)
  have b := sum_le_sum h
  rw [← mul_sum,sum_const,nsmul_eq_mul,mul_one] at b
  rw [scale_eq,mul_assoc]
  exact (mul_le_mul_of_nonneg_left b (normal_pos k).le).trans (t u a)

theorem Packed.finite (t : Packed U) (N : ℕ) (u : ↑S ⊆ U)
    (l : ∀ x ∈ S, 2^k ≤ x) (r : ∀ x ∈ S, x < 2^(k+N)) :
    scale k * ∑ x ∈ S, 1/((x:ℝ)+1) ≤ envelope k := by
  induction N generalizing k S with
  | zero =>
    have e : S = ∅ := eq_empty_iff_forall_notMem.mpr fun x h => (l _ h).not_gt (r _ h)
    simpa only [e,sum_empty,mul_zero] using envelope_nonneg k
  | succ N ih =>
    let L := S.filter (fun x => x < 2^(k+1))
    let R := S.filter (fun x => ¬ x < 2^(k+1))
    have a := t.slice (S := L) (k := k) (fun _ h => u (mem_filter.mp h).1) (by
      intro x h
      obtain ⟨m,p⟩ := mem_filter.mp h
      rw [pow_succ,mul_two] at p
      exact ⟨l x m,p⟩)
    have b := ih (k := k+1) (S := R) (fun _ h => u (mem_filter.mp h).1)
      (fun _ h => le_of_not_gt (mem_filter.mp h).2)
      (fun x h => by rw [show k+1+N=k+(N+1) by omega]; exact r x (mem_filter.mp h).1)
    rw [← sum_filter_add_sum_filter_not S (fun x => x < 2^(k+1)),mul_add,envelope_step k]
    refine add_le_add a (le_trans ?_ (mul_le_mul_of_nonneg_left b damp_pos.le))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (scale_step k) (sum_nonneg fun _ _ => by positivity)

theorem Packed.reciprocals (t : Packed U) (u : ↑S ⊆ U) (l : ∀ x ∈ S, 2^k ≤ x) :
    scale k * ∑ x ∈ S, 1/((x:ℝ)+1) ≤ envelope k := by
  apply t.finite (S.sup id) u l
  intro x hx
  have e : x ≤ S.sup id := le_sup (f := id) hx
  exact (e.trans (Nat.le_add_left _ k)).trans_lt Nat.lt_two_pow_self

end
end Occupancy
end ConjectureLab.Collatz
