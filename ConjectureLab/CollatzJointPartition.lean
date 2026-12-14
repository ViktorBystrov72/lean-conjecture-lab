module

public import ConjectureLab.CollatzJointRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Summing a periodic numerator over a dyadic interval
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Joint

noncomputable section

open Finset Filter Partners Savings InverseMass Real ResidueBounds

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

def band (q k : ℕ) :=
  Ico (3*q*2^(k+1)) (6*q*2^(k+1))

def due (F : ℕ → ℝ) (x : ℕ) : ℝ := if 3 ∣ x then 0 else F x/((x:ℝ)-2)

def cost (q k : ℕ) := ∑ x ∈ band q k, due (fee k) x

theorem band_next (q k : ℕ) : band q (k+1) = band (2*q) k := by
  unfold band
  rw [pow_succ 2 (k+1)]
  congr 1 <;> ring

theorem slice (F : ℕ → ℝ) (p d : ℕ) :
    ∑ x ∈ Ico (d*p) ((d+1)*p), F x = ∑ a ∈ range p, F (d*p+a) := by
  rw [sum_Ico_eq_sum_range,Nat.succ_mul,Nat.add_sub_cancel_left]

theorem slice_three (F : ℕ → ℝ) (p d : ℕ) :
    ∑ x ∈ Ico (d*p) ((d+3)*p), F x =
      ∑ a ∈ range p, (F (d*p+a) + F (d*p+a+p) + F (d*p+a+p+p)) := by
  have a (v : ℕ) : d*p+v+p = (d+1)*p+v := by rw [Nat.succ_mul]; omega
  have b (v : ℕ) : (d+1)*p+v+p = (d+2)*p+v := by rw [Nat.succ_mul (d+1)]; omega
  simp only [a,b,sum_add_distrib,← slice]
  rw [sum_Ico_consecutive _ (Nat.mul_le_mul_right _ (by omega))
    (Nat.mul_le_mul_right _ (by omega)),sum_Ico_consecutive _
    (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))]

theorem partition (F : ℕ → ℝ) (p d q : ℕ) :
    ∑ x ∈ Ico (d*p) ((d+3*q)*p), F x =
      ∑ a ∈ range p, ∑ j ∈ range q,
        (F ((d+3*j)*p+a) + F ((d+3*j)*p+a+p) + F ((d+3*j)*p+a+p+p)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    simp only [sum_range_succ _ q]
    rw [sum_add_distrib,← slice_three,
      ← ih, sum_Ico_consecutive _ (Nat.mul_le_mul_right _ (by omega))
        (Nat.mul_le_mul_right _ (by omega)), Nat.mul_succ,← Nat.add_assoc]

theorem normalized {F : ℕ → ℝ} (l : 0 < p) (e : ∀ a z, F (p*z+a) = F a)
    (a d : ℕ) : due F (d*p+a) = weight p (d*p+a) * (F a / p) := by
  rw [due,weight,Nat.mul_comm d p,e]
  split
  · rw [zero_mul]
  rw [div_mul_div_comm,mul_comm (p:ℝ),mul_div_mul_right _ _ (by positivity)]

theorem integrate {F : ℕ → ℝ} (e : ∀ a z, F (2^(k+1)*z+a) = F a) (q : ℕ) :
    ∑ x ∈ band q k, due F x =
      ∑ a ∈ range (2^(k+1)), row q (2^(k+1)) a * (F a / (2:ℝ)^(k+1)) := by
  rw [band,show 6*q=3*q+3*q by omega,partition]
  apply sum_congr rfl
  intro a _
  rw [row,sum_mul]
  apply sum_congr rfl
  intro j _
  let p := 2^(k+1)
  let d := 3*(q+j)
  have h : 0 < p := by unfold p; positivity
  have r (i : ℕ) : i*p+a+p = (i+1)*p+a := by rw [Nat.succ_mul]; omega
  rw [show 3*q+3*j=d by unfold d; omega,triple,add_mul,add_mul]
  change due F (d*p+a) + due F (d*p+a+p) + due F (d*p+a+p+p) =
    weight p (d*p+a) * _ + weight p (d*p+a+p) * _ + weight p (d*p+a+p+p) * _
  simp only [r,normalized h e,p,Nat.cast_pow,Nat.cast_ofNat]

end
end Joint
end ConjectureLab.Collatz
