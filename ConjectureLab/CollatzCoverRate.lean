module

public import ConjectureLab.CollatzDefectCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform error estimates from a single inverse cover

For a given supply of unit predecessors a block takes time t for d
odd inputs. Any real base above three with rho^d at least 2^t
suffices for an exponential estimate at every depth.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Frontier
open Finset

noncomputable section

open Partners

variable {d t s m n x y z : ℕ} {ρ A B : ℝ}

/-- Use a common clock at each length. Both the binary multiplier
and the error must fit under the chosen exponential bound. -/
def Control (ρ A B : ℝ) (m : ℕ) : Prop :=
  ∃ k : ℕ, (2:ℝ)^k ≤ A*ρ^m ∧ ∀ x : ℕ, ¬3 ∣ x → ∃ y, Path k m y x ∧
    (2:ℝ)^k*x ≤ 3^m*y + B*ρ^m

private theorem rough (p : Path t d y x) :
    (2:ℝ)^t*x ≤ 3^d*y + 3^t := by
  have h := (shortcut_envelope t y).2
  rw [p.1,p.2,mul_add] at h
  exact_mod_cast (show 2^t*x ≤ 3^d*y + 3^t by omega)

private theorem base_control (m t : ℕ) (le : 4*m ≤ t) (hr : 3 < ρ)
    (big : (3:ℝ)^t ≤ B) : Control ρ (3^t) B m := by
  have c : 1 ≤ ρ^m := one_le_pow₀ (by linarith)
  have a : (3:ℝ)^t ≤ 3^t*ρ^m := le_mul_of_one_le_right (by positivity) c
  refine ⟨t,(pow_le_pow_left₀ (by norm_num) (by norm_num) _).trans a,fun x u => ?_⟩
  obtain ⟨S,num,h⟩ := inverse_tree u (d := m) (Nat.zero_le m)
    (by simpa using le : 4*m + 2*0 ≤ t)
  obtain ⟨y,hy⟩ := card_pos.mp (num.symm ▸ Nat.two_pow_pos 0)
  have p := (h y hy).2
  exact ⟨y,p,(rough p).trans (add_le_add le_rfl
    (a.trans (mul_le_mul_of_nonneg_right big (by linarith))))⟩

theorem Control.extend (c : Control ρ A B m) (supply : Supply d t)
    (hr : 3 < ρ) (price : (2:ℝ)^t ≤ ρ^d) (room : 3^t*A+3^d*B ≤ B*ρ^d) :
    Control ρ A B (m+d) := by
  obtain ⟨k,price',h⟩ := c
  have r : 0 < ρ := by linarith
  have total : (2:ℝ)^(k+t) ≤ A*ρ^(m+d) := by
    rw [pow_add,pow_add,← mul_assoc]
    exact mul_le_mul price' price (by positivity) ((by positivity : (0:ℝ) ≤ 2^k).trans price')
  refine ⟨k+t,total,fun x u => ?_⟩
  obtain ⟨z,uz,p⟩ := supply x u
  obtain ⟨y,q,b⟩ := h z uz
  refine ⟨y,q.join p,?_⟩
  have a1 := mul_le_mul_of_nonneg_left (rough p) (show (0:ℝ) ≤ 2^k by positivity)
  have a2 := mul_le_mul_of_nonneg_left b (show (0:ℝ) ≤ 3^d by positivity)
  have a3 := mul_le_mul_of_nonneg_right price' (show (0:ℝ) ≤ 3^t by positivity)
  have a4 := mul_le_mul_of_nonneg_right room (show 0 ≤ ρ^m by positivity)
  rw [pow_add,pow_add,pow_add]
  linarith only [a1,a2,a3,a4]

theorem Supply.control (supply : Supply d t) (hd : 0 < d)
    (hr : 3 < ρ) (price : (2:ℝ)^t ≤ ρ^d) :
    ∃ A B : ℝ, ∀ m, Control ρ A B m := by
  let A := (3:ℝ)^(4*d)
  let B := max A (3^t*A/(ρ^d-3^d))
  have gap : 0 < ρ^d-3^d :=
    sub_pos.mpr (pow_lt_pow_left₀ hr (by norm_num) hd.ne')
  have room : 3^t*A+3^d*B ≤ B*ρ^d := by
    have le := (div_le_iff₀ gap).mp (show 3^t*A/(ρ^d-3^d) ≤ B from le_max_right _ _)
    linarith only [le]
  refine ⟨A,B,?_⟩
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases small : m < d
    · exact base_control m (4*d) (by omega) hr (le_max_left _ _)
    have c := (ih (m-d) (by omega)).extend supply hr price room
    rwa [Nat.sub_add_cancel (by omega : d ≤ m)] at c


def Rate (ρ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 0 < n → (defect m n : ℝ) ≤ C*ρ^m

private theorem control_high (pn : 0 < n) (hm : 0 < m)
    (paths : ∀ x : ℕ, ¬3 ∣ x → ∃ y, Path t m y x ∧
      (2:ℝ)^t*x ≤ 3^m*y + B*ρ^m) (dv : 2^t ∣ orbit grow m n) :
    (defect m n : ℝ) ≤ B*ρ^m := by
  obtain ⟨x,e⟩ := dv
  have unit : ¬3 ∣ x := fun a => unit_at pn hm (e.symm ▸ dvd_mul_of_dvd_right a _)
  obtain ⟨y,p,h⟩ := paths x unit
  have le : (3:ℝ)^m*y ≤ 3^m*rightmost m n := by
    exact_mod_cast Nat.mul_le_mul_left (3^m) (le_rightmost ((image_of_path p).trans e.symm))
  have eq : (2:ℝ)^t*x = 3^m*rightmost m n + defect m n := by
    exact_mod_cast e.symm.trans (defect_eq m n)
  linarith only [le,eq,h]

private theorem control_low (pn : 0 < n) (dv : ¬2^t ∣ orbit grow (m+1) n) :
    defect (m+1) n ≤ 3*defect m n + 2^t := by
  have e : orbit grow (m+1) n = grow (orbit grow m n) := grow_add m 1 n
  rw [e] at dv
  have p := (Nat.mul_pos (Nat.pow_pos (by decide)) pn).trans_le (grow_lower n m)
  have last := last_bit p dv
  have w := defect_eq (m+1) n
  rw [pow_succ,e] at w
  have l := Nat.mul_le_mul_left (3^m) (rightmost_next m n)
  linarith only [last,w,l,defect_eq m n,Nat.two_pow_pos t]

theorem rate_of_control (hr : 3 < ρ) (h : ∀ m, Control ρ A B m) : Rate ρ := by
  let C := max (max 1 B) (A*ρ/(ρ-3))
  have r : 0 < ρ := by linarith
  have cp : 0 < C := (show (0:ℝ)<1 by norm_num).trans_le
    ((le_max_left _ _).trans (le_max_left _ _))
  have room : 3*C+A*ρ ≤ C*ρ := by
    have le := (div_le_iff₀ (by linarith : 0 < ρ-3)).mp
      (show A*ρ/(ρ-3) ≤ C from le_max_right _ _)
    linarith only [le]
  refine ⟨C,cp,?_⟩
  intro m n pn
  induction m with
  | zero =>
    have a : defect 0 n = 0 := by
      have b := defect_eq 0 n
      rw [orbit,pow_zero,one_mul] at b
      have := rightmost_ge 0 n
      omega
    rw [a,Nat.cast_zero,pow_zero,mul_one]
    exact cp.le
  | succ m ih =>
    obtain ⟨t,c,paths⟩ := h (m+1)
    by_cases dv : 2^t ∣ orbit grow (m+1) n
    · exact (control_high pn (Nat.succ_pos m) paths dv).trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by positivity))
    have a : (defect (m+1) n:ℝ) ≤ 3*defect m n + (2:ℝ)^t := by
      exact_mod_cast control_low pn dv
    rw [pow_succ] at c ⊢
    linarith only [a,c,ih,mul_le_mul_of_nonneg_right room (show 0 ≤ ρ^m by positivity)]

theorem Supply.rate (supply : Supply d t) (hd : 0 < d)
    (hr : 3 < ρ) (price : (2:ℝ)^t ≤ ρ^d) : Rate ρ := by
  obtain ⟨_,_,h⟩ := supply.control hd hr price
  exact rate_of_control hr h

end
end Frontier
end ConjectureLab.Collatz
