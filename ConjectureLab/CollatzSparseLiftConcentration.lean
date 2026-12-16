module

public import ConjectureLab.CollatzSparseLiftMean
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite exponential lower-tail inequality on widths

Natural powers of two encode the exceptional fraction. This proof
uses no real logarithms or independence assumptions.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts

open Frontier Finset

noncomputable section

variable {n m a b c x y z k h i j u v s t r d q w : ℕ}

theorem bernoulli (x v m : ℕ) :
    x^m * (x+m*v) ≤ (x+v)^m*x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,pow_succ]
    have e := Nat.mul_le_mul_right (x+v) ih
    have p : 0 ≤ x^m*m*v*v := Nat.zero_le _
    linarith only [e,p]

theorem halve_power (F v m : ℕ) (pos : 0 < m) (fit : F ≤ m*v) :
    2*(F-v)^m ≤ F^m := by
  rcases le_or_gt F v with le|lt
  · rw [Nat.sub_eq_zero_of_le le,zero_pow pos.ne',mul_zero]
    exact Nat.zero_le _
  let x := F-v
  have back : x+v=F := by unfold x; omega
  have v1 := bernoulli x v m
  rw [back] at v1
  have v2 := Nat.mul_le_mul_left (x^m) (show 2*x ≤ x+m*v by omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < x by omega)
  change 2*x^m*x ≤ _
  linarith only [v1,v2]

theorem save_weights (r s : ℕ) (pos : 0 < m)
    (fit : 2*3^(d+t) ≤ m*(t*3^(t-1))) :
    2^(r+s)*factor d t^(m*(r+s)) ≤ (2*3^(d+t))^(m*(r+s)) := by
  have e := Nat.pow_le_pow_left (halve_power _ _ _ pos fit) (r+s)
  rwa [mul_pow,← pow_mul,← pow_mul] at e

theorem bad_mono {A B N : ℕ} (n k r : ℕ) (cut : B ≤ A) :
    bad n N k A r ⊆ bad n N k B r := by
  intro i hi
  obtain ⟨lt,le⟩ := mem_filter.mp hi
  have sub : visible (n+i) k B ⊆ visible (n+i) k A :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans cut⟩
  exact mem_filter.mpr ⟨lt,(card_le_card sub).trans le⟩

theorem few_at_level {N : ℕ} (r s : ℕ)
    (room : (d+t)*(m*(r+s))+2 ≤ n) (gap : 2^(k+4) < 3^d)
    (fit : 3^(t-1) ≤ 2^(k+2)) (pos : 0 < m)
    (save : 2*3^(d+t) ≤ m*(t*3^(t-1)))
    (cover : N ≤ Frontier.period ((d+t)*(m*(r+s)))*b) :
    (bad n N k ((d+t)*(m*(r+s))) r).card * 2^s ≤ Frontier.period ((d+t)*(m*(r+s)))*b := by
  let q := m*(r+s)
  let J := (bad n N k ((d+t)*q) r).card
  let P := Frontier.period ((d+t)*q)
  have h : J*2^(q-r) ≤ b*(2*factor d t^q) := covered_widths r room gap fit cover
  have l : r ≤ q := (Nat.le_add_right r s).trans (Nat.le_mul_of_pos_left _ pos)
  have reduced : 2^(r+s)*factor d t^q ≤ (2*3^(d+t))^q := save_weights r s pos save
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos q)
  change J*2^s*2^q ≤ P*b*2^q
  calc
    _ = J*2^(q-r)*2^(r+s) := by
      rw [mul_assoc,mul_assoc,← pow_add,← pow_add,show q-r+(r+s)=s+q by omega]
    _ ≤ b*(2*factor d t^q)*2^(r+s) := Nat.mul_le_mul_right _ h
    _ = 2*b*(2^(r+s)*factor d t^q) := by ring
    _ ≤ 2*b*(2*3^(d+t))^q := Nat.mul_le_mul_left _ reduced
    _ = P*b*2^q := by unfold P Frontier.period; rw [mul_pow,pow_mul]; ring

theorem few_general {A N : ℕ} (r s : ℕ) (room : A+2 ≤ n) (gap : 2^(k+4) < 3^d)
    (fit : 3^(t-1) ≤ 2^(k+2)) (pos : 0 < m) (save : 2*3^(d+t) ≤ m*(t*3^(t-1)))
    (enough : (d+t)*(m*(r+s)) ≤ A) (cover : N ≤ Frontier.period A*b) :
    (bad n N k A r).card * 2^s ≤ Frontier.period A*b := by
  apply (Nat.mul_le_mul_right _ (card_le_card (bad_mono n k r enough))).trans
  obtain ⟨L,eq⟩ := Nat.exists_eq_add_of_le enough
  rw [eq,period_add,mul_assoc] at cover ⊢
  exact few_at_level r s (by omega) gap fit pos save cover

theorem parameters (k : ℕ) :
    ∃ d t m : ℕ, 2^(k+4) < 3^d ∧ 3^(t-1) ≤ 2^(k+2) ∧ 0 < m ∧
      2*3^(d+t) ≤ m*(t*3^(t-1)) ∧ (d+t)*m ≤ 870*2^k := by
  let d := Nat.log 3 (2^(k+4))+1
  let t := Nat.log 3 (2^(k+2))+1
  let m := (288*2^k)/t+1
  have gap : 2^(k+4) < 3^d := Nat.lt_pow_succ_log_self (by decide) _
  have fit : 3^(t-1) ≤ 2^(k+2) := Nat.pow_log_le_self _ (Nat.two_pow_pos _).ne'
  have tp : 2 ≤ t := by
    have le : 3 ≤ (2:ℕ)^(k+2) :=
      (show 3 ≤ (2:ℕ)^2 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact Nat.succ_le_succ (Nat.log_pos (by decide) le)
  have tu : t ≤ 2*2^k := by
    have r := Nat.log_lt_of_lt_pow (Nat.two_pow_pos (k+2)).ne'
      (Nat.pow_lt_pow_left (by decide : 2<3) (by omega))
    have v := Nat.lt_two_pow_self (n:=k)
    unfold t
    omega
  have dt : d ≤ t+2 := by
    have q : 2^(k+2) < 3^t := Nat.lt_pow_succ_log_self (by decide) _
    have w : 2^(k+4) < 3^(t+2) := by
      rw [show k+4=k+2+2 by omega,pow_add 2 (k+2),pow_add 3 t]
      exact Nat.mul_lt_mul_of_lt_of_le q (by decide) (by decide)
    exact Nat.log_lt_of_lt_pow (Nat.two_pow_pos _).ne' w
  have d1 : 2*3^(d+1) ≤ 288*2^k := by
    have h := Nat.pow_log_le_self 3 (Nat.two_pow_pos (k+4)).ne'
    unfold d
    rw [pow_succ,pow_succ]
    rw [pow_add 2 k] at h ⊢
    linarith only [h]
  have ml : 288*2^k < m*t := (Nat.div_lt_iff_lt_mul (by omega : 0 < t)).mp (Nat.lt_succ_self _)
  have mu : m*t ≤ 288*2^k+t := by
    unfold m
    rw [add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  refine ⟨d,t,m,gap,fit,Nat.succ_pos _,?_,?_⟩
  · rw [show d+t=d+1+(t-1) by omega,pow_add 3 (d+1),← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul_right _ (d1.trans ml.le)
  have v := Nat.mul_le_mul_right m (show d+t ≤ 3*t by omega)
  rw [mul_assoc,mul_comm t m] at v
  omega

theorem lower_tail {A N : ℕ} (room : A+2 ≤ n) (enough : 870*2^k*(r+s) ≤ A)
    (cover : N ≤ Frontier.period A*b) :
    (bad n N k A r).card * 2^s ≤ Frontier.period A*b := by
  obtain ⟨d,t,m,gap,fit,pos,save,small⟩ := parameters k
  apply few_general r s room gap fit pos save _ cover
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ small).trans enough

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts
