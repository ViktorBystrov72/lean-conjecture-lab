module

public import ConjectureLab.CollatzSparseLiftDigits
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Frequencies of pairs in a complete period

Summing over admissible small units gives the exact frequency of
a specified first run and intervening zero length among inputs
whose two odd runs exceed the width threshold.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts

open Frontier Finset

noncomputable section

variable {n m a b c x y z k h i j u v s t r d q w : ℕ}

open scoped Classical

theorem count_units (B : ℕ) :
    ((range (B+1)).filter fun v => ¬3 ∣ v).card = B-B/3 := by
  have eq : ((range (B+1)).filter fun v => 3 ∣ v) =
      (range (B/3+1)).image (fun i => 3*i) := by
    ext v
    simp only [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨h,i,rfl⟩
      exact ⟨i,by omega,rfl⟩
    rintro ⟨i,h,rfl⟩
    exact ⟨by omega,dvd_mul_right _ _⟩
  have e := card_filter_add_card_filter_not (s:=range (B+1)) (fun v => 3 ∣ v)
  rw [eq,card_image_of_injective _ (by intro i j h; dsimp at h; omega),
    card_range,card_range] at e
  omega

theorem digits_card (h D : ℕ) :
    (digits h D).card = (3^(h+1)/2^D) - (3^(h+1)/2^D)/3 :=
  count_units _

theorem digit_lt {D : ℕ} (pos : 0 < D) (mem : v ∈ digits h D) : v < 3^(h+1) := by
  obtain ⟨unit,le⟩ := mem_digits.mp mem
  have vp : 0 < v := by omega
  exact (lt_mul_of_one_lt_left vp (Nat.one_lt_pow pos.ne' (by decide))).trans_le le

def seen (n k a c : ℕ) : ℕ := if Occurs n k a c then 1 else 0

theorem seen_eq (cp : 0 < c) (room : a+c ≤ n)
    (raw : 2^c-1=3^j*w) (unit : ¬3 ∣ w) (depth : a=j+(h+1)) :
    seen n k a c = ∑ v ∈ digits h (k+c+1),
      if 2^(n+(k+c+1))*v ≡ 2^a*w [MOD 3^(h+1)] then 1 else 0 := by
  have eq := reduced_iff (k:=k) cp room raw unit depth
  by_cases occ : Occurs n k a c
  · obtain ⟨v,mem,e⟩ := eq.mp occ
    rw [sum_eq_single_of_mem v mem,ite_eq_left e,seen,ite_eq_left occ]
    intro u mu ne
    apply ite_eq_right
    intro eu
    have vu := (eu.trans e.symm).cancel_left_of_coprime (Routing.pow32 _ _)
    exact ne (vu.eq_of_lt_of_lt (digit_lt (by omega) mu) (digit_lt (by omega) mem))
  rw [seen,ite_eq_right occ]
  symm
  exact sum_eq_zero fun v mem => ite_eq_right (fun e => occ (eq.mpr ⟨v,mem,e⟩))

theorem one_phase (n D h : ℕ) (uv : ¬3 ∣ v) (uw : ¬3 ∣ w) :
    (∑ i ∈ range (Frontier.period h),
      if 2^(n+i+D)*v ≡ w [MOD 3^(h+1)] then 1 else 0) = 1 := by
  obtain ⟨i,lt,e⟩ := Frontier.visit h (n+D) uv uw
  rw [show n+D+i=n+i+D by omega] at e
  rw [sum_eq_single_of_mem i (mem_range.mpr lt),ite_eq_left e]
  intro j hj ne
  apply ite_eq_right
  intro t
  have p := (Coalescence.phase_eq uv).mp (t.trans e.symm)
  have z := Nat.ModEq.add_left_cancel' n (Nat.ModEq.add_right_cancel' D p)
  exact ne (z.eq_of_lt_of_lt (mem_range.mp hj) lt)

theorem phase_total (k : ℕ) (cp : 0 < c) (room : a+c ≤ n)
    (raw : 2^c-1=3^j*w) (unit : ¬3 ∣ w) (depth : a=j+(h+1)) :
    ∑ i ∈ range (Frontier.period h), seen (n+i) k a c = (digits h (k+c+1)).card := by
  calc
    _ = ∑ i ∈ range (Frontier.period h), ∑ v ∈ digits h (k+c+1),
        if 2^(n+i+(k+c+1))*v ≡ 2^a*w [MOD 3^(h+1)] then 1 else 0 :=
      sum_congr rfl (fun _ _ => seen_eq cp (by omega) raw unit depth)
    _ = _ := by
      rw [sum_comm,card_eq_sum_ones]
      apply sum_congr rfl
      intro v mem
      exact one_phase _ _ _ (mem_digits.mp mem).1 (unit_target _ unit)

theorem period_total (k L b : ℕ) (cp : 0 < c) (room : a+c ≤ n)
    (raw : 2^c-1=3^j*w) (unit : ¬3 ∣ w) (depth : a=j+(h+1)) :
    ∑ i ∈ range (Frontier.period (h+L)*b), seen (n+i) k a c =
      (3^L*b)*(digits h (k+c+1)).card := by
  rw [period_add,mul_assoc,sum_grid,sum_comm]
  calc
    _ = ∑ _z ∈ range (3^L*b), (digits h (k+c+1)).card := by
      apply sum_congr rfl
      intro z _
      simp_rw [← add_assoc n,add_right_comm n _ (Frontier.period h*z)]
      exact phase_total _ cp (by omega) raw unit depth
    _ = _ := by simp

theorem phase_bound (h D : ℕ) :
    2^(D+1)*(digits h D).card ≤ 3*Frontier.period h := by
  rw [digits_card,pow_succ',Frontier.period,← mul_assoc 3,mul_comm 3 2,mul_assoc 2 3,
    ← pow_succ' 3 h,mul_assoc]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans
    (Nat.mul_div_le _ _))

theorem seen_bound {A N : ℕ} (k : ℕ) (cp : 0 < c) (room : a+c ≤ n)
    (cut : a ≤ A) (cover : N ≤ Frontier.period A*b) :
    2^(k+c+2)*(∑ i ∈ range N, seen (n+i) k a c) ≤ 3*(Frontier.period A*b) := by
  by_cases hit : ∃ i, Occurs (n+i) k a c
  · obtain ⟨i,e⟩ := hit
    have p := Nat.one_lt_pow cp.ne' (by decide : 1 < 2)
    obtain ⟨j,w,unit,raw⟩ := Nat.exists_eq_pow_mul_and_not_dvd
      (show 2^c-1 ≠ 0 by omega) 3 (by decide)
    have low := valuation_low e (show 3^j ∣ 2^c-1 from ⟨w,raw⟩)
    let h := a-j-1
    have depth : a=j+(h+1) := by unfold h; omega
    obtain ⟨L,rfl⟩ := Nat.exists_eq_add_of_le (show h ≤ A by omega)
    have le : ∑ z ∈ range N, seen (n+z) k a c ≤
        ∑ z ∈ range (Frontier.period (h+L)*b), seen (n+z) k a c :=
      sum_le_sum_of_subset_of_nonneg (range_mono cover) (by intros; exact Nat.zero_le _)
    apply (Nat.mul_le_mul_left _ le).trans
    rw [period_total k L b cp room raw unit depth,period_add,mul_left_comm,
      mul_assoc (Frontier.period h),← mul_assoc 3,mul_comm (3*Frontier.period h)]
    exact Nat.mul_le_mul_left _ (phase_bound h (k+c+1))
  have z : ∑ i ∈ range N, seen (n+i) k a c = 0 :=
    sum_eq_zero fun i _ => ite_eq_right (fun p => hit ⟨i,p⟩)
  rw [z,mul_zero]
  exact Nat.zero_le _

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts
