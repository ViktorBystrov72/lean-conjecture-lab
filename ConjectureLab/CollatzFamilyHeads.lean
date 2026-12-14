module

public import ConjectureLab.CollatzFamilyBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Prescribing both binary ends within a single class

At a positive start reaching one, fix a leading block. At a set
of depths with bounded gaps we can choose a short interval carrying
that block, with many partners for every allowed trailing block.
The gap bound depends only on the leading block.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Positions
open Finset

noncomputable section

open Partners Frontier Savings

variable {n m y d i k X D V : ℕ}

private theorem stay (p : 0 < D) (e : V/(D*2^i)=2*m+1)
    (lo : D*y ≤ V) (near : 2^(2*m+2)*(V-D*y) < V) :
    y/2^(i+1) = m := by
  have pos := Nat.mul_pos p (Nat.two_pow_pos i)
  have a := (Nat.le_div_iff_mul_le pos).mp e.ge
  have b := (Nat.div_lt_iff_lt_mul pos).mp
    (show V/(D*2^i) < 2*m+2 by omega)
  have l := (Nat.mul_le_mul_right (V-D*y)
    (show 2*m+2 ≤ 2^(2*m+2) from Nat.lt_two_pow_self.le)).trans_lt near
  have g : V-D*y < D*2^i := Nat.lt_of_mul_lt_mul_left (l.trans b)
  refine le_antisymm (Nat.le_of_lt_succ ?_) ?_
  · apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    apply Nat.lt_of_mul_lt_mul_left (a := D)
    rw [pow_succ]
    linarith only [lo,b]
  · apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
    apply Nat.le_of_mul_le_mul_left _ p
    rw [pow_succ]
    have s : V ≤ D*y+D*2^i := by omega
    linarith only [s,a]

/-- Every integer in the same interval has this head. -/
theorem same_head {z : ℕ} (l : k ≤ i) (f : z/2^k = X) (g : 2^k*X/2^i=m) :
    z/2^i=m := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [pow_add,← Nat.div_div_eq_div_mul,Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)] at g
  rw [pow_add,← Nat.div_div_eq_div_mul,f,g]

private theorem scale_head (h : ∃ t, orbit grow d n = 2^t)
    {a j : ℕ} (e : orbit grow d n/(3^d*2^k)/(2^a*3^j)=m) :
    orbit grow (d+j) n / (3^(d+j)*2^(k+a+2*j))=m := by
  obtain ⟨t,g⟩ := h
  rw [Nat.div_div_eq_div_mul,g] at e
  rw [grow_add,g,grow_powers,pow_add 2 t,pow_add 3,pow_add 2 (k+a),pow_add 2 k,
    show 3^d*3^j*(2^k*2^a*2^(2*j)) = (3^d*2^k*(2^a*3^j))*2^(2*j) by ring,
    Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]
  exact e

private theorem large_quotient {B : ℕ} (pn : 0 < n) (h : Can d (k+B) n) :
    B ≤ orbit grow d n / (3^d*2^k) := by
  obtain ⟨z,e⟩ := h
  have a := Nat.le_mul_of_pos_right (2^B) (source_pos pn e)
  rw [Nat.le_div_iff_mul_le (by positivity),e,pow_add]
  have c := Nat.mul_le_mul_left (3^d*2^k) (Nat.lt_two_pow_self.le.trans a)
  have f := Nat.mul_le_mul_left (2^k*2^B) (grow_lower z d)
  linarith only [c,f]


private theorem far {a t : ℕ} (h : orbit grow a n = 2^t)
    (l : 4*(a+10) ≤ d) (high : orbit grow d n ≤ 2*(3^d*y)) :
    2^((d+3)/4)*n ≤ y := by
  let s := d/4
  have lo : a ≤ s := by unfold s; omega
  have cap : 4*162^s ≤ 192^s := by
    obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le (show 10 ≤ s by unfold s; omega)
    rw [e,pow_add,pow_add,← mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
  have A : 2*(3^(4*s)*(2^(s+1)*n)) ≤ orbit grow (4*s) n := by
    rw [pow_succ,pow_mul]
    rw [show 162=(3:ℕ)^4*2 by decide,mul_pow] at cap
    linarith only [(Nat.mul_le_mul_right n cap).trans (fast h lo)]
  obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le (show 4*s ≤ d by unfold s; omega)
  have B := (grow_lower (orbit grow (4*s) n) i).trans
    (show orbit grow i (orbit grow (4*s) n) ≤ 2*(3^d*y) by rw [← grow_add,← e]; exact high)
  apply le_trans (Nat.mul_le_mul_right n
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show (d+3)/4 ≤ s+1 by unfold s; omega)))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*3^d by positivity)
  rw [e,pow_add] at B ⊢
  linarith only [B,Nat.mul_le_mul_left (3^i) A]

/-- The depth and the position of the leading block are selected
before the parameters of the trailing blocks and their multiplicity. -/
theorem head_windows (m : ℕ) :
    ∃ J : ℕ, ∀ n : ℕ, 0 < n → ReachesOne step n → ∃ A : ℕ,
      ∀ d ≥ A, ∃ e i, d ≤ e ∧ e ≤ d+J ∧
        ∀ {k r q b j t : ℕ}, A+210*k ≤ d → 0 < j → Cover q j t →
          r+t+4*q+6*b ≤ k → ∃ X, Family n e k X r q b ∧
            ∀ y, y/2^k=X → y/2^i=m ∧ 2^((e+3)/4)*n ≤ y := by
  obtain ⟨N,J,avail⟩ := Choices.smooth_prefix_bounded (2*m+1) (by omega)
  refine ⟨J,fun n pn reach => ?_⟩
  obtain ⟨a,t₀,z⟩ := (reaches_iff_grow pn).mp reach
  obtain ⟨B,_,save⟩ := after_one pn reach
  obtain ⟨C,make⟩ := families_after_one pn reach
  let A := 4*(a+10)+B+C+210*(N+2*m+2)
  refine ⟨A,fun d hd => ?_⟩
  let l := (d-A)/210
  have high : B+210*(l+N) ≤ d := by unfold l; unfold A at *; omega
  obtain ⟨u,w,le,g⟩ := avail _ (large_quotient pn (save d _ high))
  have e := scale_head (n := n) ⟨_,after_power z
    (show a ≤ d by unfold A at hd; omega)⟩ g
  refine ⟨d+w,l+u+2*w+1,by omega,by omega,?_⟩
  intro k r q b j t dl hj p room
  have budget : C+210*(k+(2*m+2)) ≤ d+w := by
    unfold A at dl
    linarith only [dl,Nat.zero_le a,Nat.zero_le B,Nat.zero_le N,Nat.zero_le w]
  have kl : k ≤ l := (Nat.le_div_iff_mul_le (by decide : 0 < 210)).mpr (by
    rw [mul_comm]; exact Nat.le_sub_of_add_le' dl)
  obtain ⟨X,_,f,lo,h⟩ := make budget hj p room
  have head := stay (by positivity) e lo h
  have ki : k ≤ l+u+2*w+1 := kl.trans
    (((Nat.le_add_right _ u).trans (Nat.le_add_right _ (2*w))).trans (Nat.le_add_right _ 1))
  refine ⟨_,f,fun y hy => ⟨same_head ki hy head,?_⟩⟩
  have ht : 4*(a+10) ≤ d+w := by unfold A at hd; exact
    (((Nat.le_add_right _ B).trans (Nat.le_add_right _ C)).trans
      (Nat.le_add_right _ _)).trans (hd.trans (Nat.le_add_right _ _))
  have big : 2^((d+w+3)/4)*n ≤ 2^k*X := by
    apply far z ht
    have small := (Nat.mul_le_mul_right _ (show 2 ≤ 2^(2*m+2) from
      Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ 2*m+2 by omega))).trans_lt h
    omega
  rw [← hy] at big
  exact big.trans (Nat.mul_div_le _ _)


end
end Positions
end ConjectureLab.Collatz
