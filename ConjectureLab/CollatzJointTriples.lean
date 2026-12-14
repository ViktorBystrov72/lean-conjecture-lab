module

public import ConjectureLab.CollatzResidueBands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Upper and lower reciprocal sums on a triple of binary lifts
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Joint

noncomputable section

open Finset Filter Partners Savings InverseMass Real ResidueBounds

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

def triple (d p a : ℕ) :=
  weight p (d*p+a) + weight p (d*p+a+p) + weight p (d*p+a+p+p)

theorem prime_period (k : ℕ) : ¬3 ∣ 2^k := fun z =>
  (by decide : (3:ℕ)≠1) (((by decide : Nat.Coprime 3 2).pow_right k).eq_one_of_dvd z)

theorem one_multiple (x : ℕ) (u : ¬3 ∣ p) :
    (3 ∣ x ∧ ¬3 ∣ x+p ∧ ¬3 ∣ x+p+p) ∨
    (¬3 ∣ x ∧ 3 ∣ x+p ∧ ¬3 ∣ x+p+p) ∨
    (¬3 ∣ x ∧ ¬3 ∣ x+p ∧ 3 ∣ x+p+p) := by
  have a : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  have b : p%3=1 ∨ p%3=2 := by omega
  simp only [Nat.dvd_iff_mod_eq_zero]
  rw [Nat.add_mod (x+p) p 3,Nat.add_mod x p 3]
  rcases a with a|a|a <;> rcases b with b|b <;> simp [a,b]

theorem weight_pos (h : 3 ≤ x) : 0 ≤ weight p x := by
  have g : (3:ℝ) ≤ x := by exact_mod_cast h
  rw [weight]
  split
  · exact le_rfl
  exact div_nonneg (by positivity) (by linarith only [g])

theorem weight_floor (h : ¬3 ∣ x) (l : 3 ≤ x) (u : x ≤ d*p) :
    1/(d:ℝ) ≤ weight p x := by
  have b : 0 < d := Nat.pos_of_mul_pos_right (lt_of_lt_of_le (by omega : 0 < x) u)
  have f : (3:ℝ) ≤ x := by exact_mod_cast l
  have c : (x:ℝ) ≤ (d:ℝ)*p := by exact_mod_cast u
  rw [weight,ite_eq_right h,div_le_div_iff₀ (by positivity) (by linarith only [f])]
  linarith only [c]

theorem weight_roof (b : 32768 ≤ p) (l : 3 ≤ d) (u : d*p ≤ x) :
    weight p x ≤ (10001/10000) / d := by
  rw [weight]
  split
  · positivity
  have a : (32768:ℝ) ≤ p := by exact_mod_cast b
  have f : (3:ℝ) ≤ d := by exact_mod_cast l
  have c : (d:ℝ)*p ≤ x := by exact_mod_cast u
  have g : (98304:ℝ) ≤ (d:ℝ)*p :=
    (show (98304:ℝ)=3*32768 by norm_num).le.trans (mul_le_mul f a (by norm_num) (by positivity))
  rw [div_le_div_iff₀ (by linarith only [c,g]) (by linarith only [f])]
  linarith only [c,g]

theorem triple_lower (u : ¬3 ∣ p) (b : 32768 ≤ p) (l : 3 ≤ d) (h : a < p) :
    1/((d:ℝ)+2) + 1/((d:ℝ)+3) ≤ triple d p a := by
  have g : 3 ≤ d*p := (by decide : 3 ≤ 3*32768).trans (Nat.mul_le_mul l b)
  have e : (d+2)*p = d*p+p+p := by ring
  have f : (d+3)*p = d*p+p+p+p := by ring
  have c (x : ℕ) (h₁ : d*p ≤ x) (h₂ : x ≤ d*p+p+p) (t : ¬3 ∣ x) :
      1/((d:ℝ)+2) ≤ weight p x := by
    simpa using weight_floor t (g.trans h₁) (h₂.trans_eq e.symm)
  have z (x : ℕ) (h₁ : d*p ≤ x) (h₂ : x ≤ d*p+p+p+p) (t : ¬3 ∣ x) :
      1/((d:ℝ)+3) ≤ weight p x := by
    simpa using weight_floor t (g.trans h₁) (h₂.trans_eq f.symm)
  unfold triple
  rcases one_multiple (d*p+a) u with ⟨_,s,t⟩|⟨s,_,t⟩|⟨s,t,_⟩
  · linarith only [c _ (by omega) (by omega) s,z _ (by omega) (by omega) t,
      weight_pos (p:=p) (show 3 ≤ d*p+a by omega)]
  · linarith only [c _ (by omega) (by omega) s,z _ (by omega) (by omega) t,
      weight_pos (p:=p) (show 3 ≤ d*p+a+p by omega)]
  linarith only [c _ (by omega) (by omega) s,z _ (by omega) (by omega) t,
    weight_pos (p:=p) (show 3 ≤ d*p+a+p+p by omega)]

theorem triple_upper (u : ¬3 ∣ p) (b : 32768 ≤ p) (l : 3 ≤ d) (a : ℕ) :
    triple d p a ≤ (10001/10000) / d + (10001/10000) / ((d:ℝ)+1) := by
  let x := d*p+a
  have h : d*p ≤ x := Nat.le_add_right _ _
  have g := weight_roof b l h
  have j := weight_roof b l (show d*p ≤ x+p by omega)
  have r := weight_roof b (show 3 ≤ d+1 by omega)
    (show (d+1)*p ≤ x+p by rw [Nat.succ_mul]; omega)
  have s := weight_roof b (show 3 ≤ d+1 by omega)
    (show (d+1)*p ≤ x+p+p by rw [Nat.succ_mul]; omega)
  push_cast at r s
  change weight p x + weight p (x+p) + weight p (x+p+p) ≤ _
  rcases one_multiple x u with ⟨z,_,_⟩|⟨_,z,_⟩|⟨_,_,z⟩
  · rw [show weight p x=0 by rw [weight,ite_eq_left z],zero_add]
    exact add_le_add j s
  · rw [show weight p (x+p)=0 by rw [weight,ite_eq_left z],add_zero]
    exact add_le_add g s
  rw [show weight p (x+p+p)=0 by rw [weight,ite_eq_left z],add_zero]
  exact add_le_add g r

end
end Joint
end ConjectureLab.Collatz
