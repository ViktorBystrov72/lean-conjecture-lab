module

public import ConjectureLab.CollatzDefectPeriod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Counting small errors in any interval of doublings

Every small error determines a binary block with exactly the prescribed
odd count. Distinct ternary residues require different blocks. The bound
also applies to intervals before the onset of periodicity.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Frontier
open Finset

noncomputable section

open Partners

variable {h k i j n d t : ℕ}

theorem unit_at (pos : 0 < n) (hd : 0 < d) : ¬3 ∣ orbit grow d n := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  exact unit_image pos h

/-- Even if the given image has too few trailing zeroes, a higher
dilation in the same residue class provides the desired binary block. -/
theorem small_code (pn : 0 < n) (hd : 0 < d) (low : defect d n < 2^t) :
    ∃ r < 2^t, oddSteps t r = d ∧ orbit grow d r ≡ orbit grow d n [MOD 3^d] := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨i,_,a⟩ := visit h t (unit_image pn h) (unit_image pn h)
  let m := 2^(t+i)*n
  let v := 2^i*orbit grow (h+1) n
  have eq : orbit grow (h+1) m = 2^t*v := by
    unfold m v
    rw [grow_scale,pow_add,mul_assoc]
  have e : orbit grow (h+1) m ≡ orbit grow (h+1) n [MOD 3^(h+1)] := by
    unfold m
    rwa [grow_scale]
  have u := transfer_defect pn low ⟨v,eq⟩ e.symm
  have mp : 0 < m := Nat.mul_pos (Nat.two_pow_pos _) pn
  have p := cut mp (u.trans_lt low) eq
  let y := rightmost (h+1) m
  obtain ⟨l,r,_⟩ := shortcut_digit_split t y
  rw [p.2] at l
  rw [p.1,p.2] at r
  refine ⟨y%2^t,Nat.mod_lt _ (Nat.two_pow_pos _),l,?_⟩
  have q : Path t (h+1) (y%2^t) (v%3^(h+1)) := ⟨r,l⟩
  apply Nat.ModEq.trans _ e
  rw [image_of_path q,eq]
  exact (Nat.mod_modEq _ _).mul_left _

theorem distinct (pn : 0 < n) (hi : i < period h) (hj : j < period h)
    (e : orbit grow (h+1) (2^(k+i)*n) ≡ orbit grow (h+1) (2^(k+j)*n) [MOD 3^(h+1)]) :
    i = j := by
  rw [grow_scale,grow_scale,pow_add 2 k,pow_add 2 k] at e
  have cop := (Nat.prime_three.coprime_iff_not_dvd.mpr (unit_image pn h)).pow_left (h+1)
  have eq := Nat.ModEq.cancel_left_of_coprime (Routing.pow32 (h+1) k)
    (Nat.ModEq.cancel_right_of_coprime cop e)
  suffices ∀ a b : ℕ, a ≤ b → b < period h → 2^a ≡ 2^b [MOD 3^(h+1)] → a = b by
    rcases le_total i j with l | l
    · exact this _ _ l hj eq
    · exact (this _ _ l hi eq.symm).symm
  intro a b ab bh f
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le ab
  rw [pow_add 2] at f
  have dv := period_dvd (h := h) (p := p)
    (Nat.ModEq.cancel_left_of_coprime (Routing.pow32 (h+1) a)
      (by rw [mul_one]; exact f.symm))
  by_cases z : p = 0
  · omega
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero z) dv
  omega


/-- A set of exponents within one period on which every error
is strictly below 2^t admits distinct t-bit representatives. -/
theorem binary_bound (pn : 0 < n) (s : Finset ℕ)
    (len : ∀ i ∈ s, i < period h)
    (low : ∀ i ∈ s, defect (h+1) (2^(k+i)*n) < 2^t) :
    s.card ≤ ((range (2^t)).filter fun r => oddSteps t r = h+1).card := by
  have supply (i : ℕ) (hi : i ∈ s) :=
    small_code (Nat.mul_pos (Nat.two_pow_pos _) pn) (Nat.succ_pos h) (low i hi)
  choose! c hc ho he using supply
  apply card_le_card_of_injOn c
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr (hc i hi),ho i hi⟩
  · intro i hi j hj eq
    apply distinct pn (len i hi) (len j hj) (k := k)
    have a := he i hi
    rw [eq] at a
    exact a.symm.trans (he j hj)

/-- The sum over every complete binary block gives a simple
exponential upper bound on the number of small errors. -/
theorem mass_bound (pn : 0 < n) (s : Finset ℕ)
    (len : ∀ i ∈ s, i < period h)
    (low : ∀ i ∈ s, defect (h+1) (2^(k+i)*n) < 2^t) :
    2^(h+1)*s.card ≤ 3^t := by
  let good := (range (2^t)).filter fun r => oddSteps t r = h+1
  calc
    _ ≤ 2^(h+1)*good.card := Nat.mul_le_mul_left _ (binary_bound pn s len low)
    _ = ∑ _r ∈ good, 2^(h+1) := by simp [mul_comm]
    _ = ∑ r ∈ good, 2^oddSteps t r := by
      apply sum_congr rfl
      intro r hr
      rw [(mem_filter.mp hr).2]
    _ ≤ ∑ r ∈ range (2^t), 2^oddSteps t r :=
      sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := parity_weight_sum _

end
end Frontier
end ConjectureLab.Collatz
