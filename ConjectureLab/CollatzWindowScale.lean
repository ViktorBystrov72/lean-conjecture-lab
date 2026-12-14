module

public import ConjectureLab.CollatzLineSpacing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Choosing the gap cutoff in a translated period window

Write H as a power of Q. Discard large gaps using the same scale
as the interval count, then bound the two coordinate spans of the
remaining lattice points. This step does not require an estimate
for linear forms in logarithms.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Periods
open Finset

open Intervals Packing

variable {ι : Type*} {s : Finset ι} {p u n : ι → ℕ} {a b H A : ℕ} {Q : ℝ}

theorem window_root {m : ℕ} (hp : 0 < H) (mp : 0 < m) :
    ∃ Q : ℝ, 1 ≤ Q ∧ Q^m = H := by
  have ho : (1:ℝ) ≤ H := by exact_mod_cast hp
  refine ⟨Real.exp (Real.log H / m),Real.one_le_exp
    (div_nonneg (Real.log_nonneg ho) (by positivity)),?_⟩
  rw [← Real.exp_nat_mul,
    mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0),Real.exp_log (by positivity)]

private theorem pick (one : 1 ≤ Q) (d : ℕ) :
    ∃ k : ℕ, rate^k ≤ Q^(19*d) ∧ 1/(2:ℝ)^k ≤ 2/Q^(20*d) := by
  have qp : 0 < Q := by linarith
  obtain ⟨k,lo,hi⟩ := exists_nat_pow_near (one_le_pow₀ (n := 20*d) one)
    (by norm_num : (1:ℝ) < 2)
  have rp := rate_pos
  refine ⟨k,?_,?_⟩
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 20 ≠ 0)).mp
    have a := pow_le_pow_left₀ (by positivity) rate_power k
    have b := pow_le_pow_left₀ (by positivity) lo 19
    rw [← pow_mul,← pow_mul, Nat.mul_comm 20,Nat.mul_comm 19,pow_mul,pow_mul] at a
    apply (a.trans b).trans_eq
    rw [← pow_mul,← pow_mul,show 20*d*19 = 19*d*20 by ring]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  rw [pow_succ'] at hi
  exact hi.le

/-- The two exponents used below are (m,d) = (108,5) and (39,1). -/
theorem ClockSample.scaled {m : ℕ} (c : ClockSample s n p u a b) (one : 1 ≤ Q)
    (eq : Q^m = H) (d : ℕ)
    (box : ∀ i ∈ s, A ≤ a*p i+b*u i ∧ a*p i+b*u i < A+H) :
    ∃ t ⊆ s, (s.card:ℝ) ≤ 171*Q^(19*d) + t.card ∧
      Span t (clock a b p u) (Q^m) ∧ Span t (fun i => gap (p i) (u i)) (2/Q^(20*d)) := by
  obtain ⟨k,r,cap⟩ := pick one d
  obtain ⟨t,sub,cnt,gaps⟩ := c.split k
  refine ⟨t,sub,by linarith only [cnt,r],?_,?_⟩
  · intro i hi j hj
    obtain ⟨l,h⟩ := box i (sub hi)
    obtain ⟨l',h'⟩ := box j (sub hj)
    rw [eq,abs_le]
    have low : (A:ℝ) ≤ clock a b p u i := by unfold clock; exact_mod_cast l
    have low' : (A:ℝ) ≤ clock a b p u j := by unfold clock; exact_mod_cast l'
    have high : clock a b p u i ≤ (A:ℝ)+H := by unfold clock; exact_mod_cast h.le
    have high' : clock a b p u j ≤ (A:ℝ)+H := by unfold clock; exact_mod_cast h'.le
    constructor <;> linarith only [low,low',high,high']
  intro i hi j hj
  obtain ⟨l,h⟩ := gaps i hi
  obtain ⟨l',h'⟩ := gaps j hj
  rw [abs_le]
  constructor <;> linarith only [l,h,l',h',cap]

end Periods
end ConjectureLab.Collatz
