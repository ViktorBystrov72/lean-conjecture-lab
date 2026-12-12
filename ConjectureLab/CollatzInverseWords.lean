module

public import ConjectureLab.CollatzInverseRule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import Mathlib.Data.Fintype.BigOperators

/-!
# Finite words for the inverse rule

The first array position records the last choice on the path. Given
the total cost, distinct label words produce distinct ternary prefixes
of length at most five times the word length plus three.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Routing
open Finset

noncomputable section

abbrev Word (n : ℕ) := Fin n → Bool

def endpt : {n : ℕ} → Word n → ℕ → ℕ
  | 0, _, x => x
  | _+1, w, x => child (w 0) (endpt (Fin.tail w) x)

def price : {n : ℕ} → Word n → ℕ → ℕ
  | 0, _, _ => 0
  | _+1, w, x => price (Fin.tail w) x + gap (w 0) (endpt (Fin.tail w) x)

variable {n k : ℕ}

theorem price_le (w : Word n) (x : ℕ) : price w x ≤ 6*n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [price]
    have g := (rule (w 0) (endpt (Fin.tail w) x)).2.1
    have h := ih (Fin.tail w)
    omega

theorem endpt_unit (w : Word (n+1)) (x : ℕ) : ¬3 ∣ endpt w x := child_unit _ _
theorem endpt_odd (w : Word (n+1)) (x : ℕ) : endpt w x % 2 = 1 := child_odd _ _

theorem endpt_inj (x : ℕ) : Function.Injective (fun w : Word n => endpt w x) := by
  induction n with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ n ih =>
    intro w v eq
    change child (w 0) (endpt (Fin.tail w) x) = child (v 0) (endpt (Fin.tail v) x) at eq
    have h : endpt (Fin.tail w) x = endpt (Fin.tail v) x := by
      cases n with
      | zero => rfl
      | succ n =>
        exact child_inj (endpt_unit _ _) (endpt_unit _ _)
          (endpt_odd _ _) (endpt_odd _ _) eq
    have t : Fin.tail w = Fin.tail v := ih h
    rw [h] at eq
    have f := label_inj eq
    exact (Fin.cons_self_tail w).symm.trans
      (by rw [f,t]; exact Fin.cons_self_tail v)

private theorem step_affine (b : Bool) (x j : ℕ) (hk : 3 ≤ k) :
    gap b (x+3^(k+1)*j) = gap b x ∧
    child b (x+3^(k+1)*j) = child b x + 3^k*(2^gap b x*j) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 3+i+1 = 4+i by omega,pow_add,mul_assoc]
  have e : (3:ℕ)^4 = 81 := rfl
  rw [e,gap_add,child_add,pow_add]
  exact ⟨rfl,by ring⟩

theorem affine (w : Word n) (x j : ℕ) (hk : 3 ≤ k) :
    price w (x+3^(k+n)*j) = price w x ∧
    endpt w (x+3^(k+n)*j) = endpt w x + 3^k*(2^price w x*j) := by
  induction n generalizing k with
  | zero => simp [endpt,price]
  | succ n ih =>
    obtain ⟨p,h⟩ := ih (Fin.tail w) (by omega : 3 ≤ k+1)
    rw [show k+(n+1) = k+1+n by omega,price,price,endpt,endpt,p,h]
    obtain ⟨a,b⟩ := step_affine (w 0) (endpt (Fin.tail w) x)
      (2^price (Fin.tail w) x*j) hk
    rw [a,b,pow_add]
    exact ⟨rfl,by ring⟩

private theorem endpt_size (w : Word n) (x : ℕ) :
    endpt w x + 1 ≤ 64^n*(x+1) := by
  induction n with
  | zero => simp [endpt]
  | succ n ih =>
    have bound (b : Bool) (z : ℕ) : child b z+1 ≤ 64*(z+1) := by
      have cap := Nat.pow_le_pow_right (show 0 < 2 by decide) (rule b z).2.1
      have le := Nat.mul_le_mul cap (show base z ≤ z+1 by unfold base; split <;> omega)
      rw [← (rule b z).2.2.2,show (2:ℕ)^6=64 by decide] at le
      omega
    rw [endpt,pow_succ',mul_assoc]
    exact (bound _ _).trans (Nat.mul_le_mul_left 64 (ih (Fin.tail w)))

/-- Total cost and a linear number of output digits recover the word,
uniformly in the size of the supplied root. -/
theorem recover (x : ℕ) {w v : Word n} (a : price w x = price v x)
    (h : endpt w x ≡ endpt v x [MOD 3^(5*n+3)]) : w = v := by
  obtain ⟨r,q,lt,rfl⟩ : ∃ r q, r < 3^(3+n) ∧ x = r + 3^(3+n)*q :=
    ⟨x%3^(3+n),x/3^(3+n),Nat.mod_lt _ (Nat.pow_pos (by decide)),(Nat.mod_add_div _ _).symm⟩
  obtain ⟨pw,hw⟩ := affine w r q (le_refl 3)
  obtain ⟨pv,hv⟩ := affine v r q (le_refl 3)
  rw [pw,pv] at a
  rw [hw,hv,a] at h
  have small (u : Word n) : endpt u r < 3^(5*n+3) := by
    apply (Nat.lt_succ_self _).trans_le ((endpt_size u r).trans ?_)
    rw [show 5*n+3=4*n+(3+n) by omega,pow_add,pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) n) lt
  exact endpt_inj r ((Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) h).eq_of_lt_of_lt
    (small w) (small v))

end
end Routing
end ConjectureLab.Collatz
