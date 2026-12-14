module

public import ConjectureLab.CollatzQueryConvolution
import Mathlib.Tactic.Ring

/-!
# An exact stride formula with nonnegative integer coefficients

Advancing by a whole period changes the count by the same polynomial
at every time, regardless of the initial time residue.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

open Finset Frontier Partners

variable {k d y h b : ℕ}

theorem via_last (t : period (d-1) ∣ h) (k y : ℕ) : via k h d d y = size k d y := by
  have e : fibre h 0 y = {2^h*y} := by
    ext x
    rw [mem,mem_singleton]
    exact ⟨fun a => image_of_path a,fun a => a.symm ▸ halves h y⟩
  rw [via,Nat.sub_self,e,sum_singleton]
  cases d with
  | zero => rw [zero_odd,zero_odd]
  | succ d =>
    rw [Nat.succ_sub_one] at t
    obtain ⟨b,rfl⟩ := t
    have v := ((power_returns d).pow b).mul_right y
    rw [one_pow,one_mul,← pow_mul] at v
    rw [size_mod,size_mod k (d+1) y]
    exact congrArg (size k (d+1)) v

def change (h d y k : ℕ) :=
  ∑ b ∈ range d, size h (d-b) y / 3^b * k.choose b

theorem stride (t : period (d-1) ∣ h) (k y : ℕ) :
    size (k+h) d y = size k d y + change h d y k := by
  rw [convolution,sum_range_succ,via_last t,add_comm,change]
  exact congrArg (size k d y + ·)
    (sum_congr rfl fun _ a => via_binomial (mem_range.mp a) t _ _)

/-- One complete period of counts through degree d determines all times. -/
theorem progression (t : period (d-1) ∣ h) (r q y : ℕ) :
    size (r+h*q) d y = size r d y + ∑ j ∈ range q, change h d y (r+h*j) := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ,← add_assoc,stride t,ih,sum_range_succ,add_assoc]

theorem one_period (k d y : ℕ) :
    let h := period (d-1)
    size k d y = size (k%h) d y + ∑ j ∈ range (k/h), change h d y (k%h+h*j) := by
  dsimp only
  conv_lhs => rw [← Nat.mod_add_div k (period (d-1))]
  exact progression (dvd_refl _) _ _ _

theorem full_period_counts (t : period (d-1) ∣ h) (k y : ℕ) :
    size (k+h) d y =
      size k d y + ∑ b ∈ range d, cell b 0 h (d-b) y * k.choose b := by
  rw [stride t,change]
  apply congrArg (size k d y + ·)
  apply sum_congr rfl
  intro b a
  have l := mem_range.mp a
  have s : span b (d-b) ∣ h := by rw [span,Nat.add_sub_of_le l.le]; exact t
  rw [← equal_cells (show 0 < d-b by omega) s 0 y,Nat.mul_div_cancel_left _ (by positivity)]

end ConjectureLab.Collatz.Census
