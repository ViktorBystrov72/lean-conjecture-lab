module

public import ConjectureLab.CollatzCommonRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Comparing errors before periodicity

At a fixed residue, increasing the number of trailing zeroes in the
image can only decrease the optimal error. The decrease can be strict.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Frontier
open Finset

noncomputable section

open Partners

variable {n m d t x : ℕ}

/-- At the exact binary valuation of the image, the odd count and
endpoint of the shortcut orbit are forced. -/
theorem path_to_odd (pn : 0 < n) (eq : orbit grow d n = 2^t*x) (odd : ¬2 ∣ x) :
    Path t d n x := by
  obtain ⟨r,c⟩ := odd_clock pn d
  have a := restore r n
  rw [c,eq] at a
  have le : r ≤ t := by
    by_contra! gt
    have dv : 2^(t+1) ∣ 2^t*x := a.symm ▸ dvd_mul_of_dvd_left
      (Nat.pow_dvd_pow 2 gt) _
    rw [pow_succ] at dv
    exact odd ((Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos _)).mp dv)
  have e : orbit shortcut r n = 2^(t-r)*x := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos r)
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le le,a]
  have p : Path r d n (2^(t-r)*x) := ⟨e,c⟩
  simpa only [Nat.add_sub_of_le le,Nat.add_zero] using p.join (halves (t-r) x)

/-- A longer time admits all the same patterns, even if the
available time is still below the bound for periodicity. -/
theorem precision_mono (pn : 0 < n) (eq : orbit grow d n = 2^t*x) (odd : ¬2 ∣ x)
    (dv : 2^t ∣ orbit grow d m) (same : orbit grow d n ≡ orbit grow d m [MOD 3^d]) :
    defect d m ≤ defect d n := by
  obtain ⟨v,e⟩ := dv
  rw [eq,e] at same
  have p := path_to_odd (pn.trans_le (rightmost_ge d n)) ((rightmost_eq d n).trans eq) odd
  obtain ⟨z,q,off⟩ := transplant p (Nat.ModEq.cancel_left_of_coprime (Routing.pow32 d t) same)
  apply defect_le ((image_of_path q).trans e.symm)
  have a := defect_eq d n
  rw [eq] at a
  rw [e]
  omega

theorem period_decrease (pn : 0 < n) (h k : ℕ) :
    defect (h+1) (2^(k+period h)*n) ≤ defect (h+1) (2^k*n) := by
  have pos := Nat.mul_pos (Nat.two_pow_pos k) pn
  have p := (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3)) pos).trans_le
    (grow_lower _ (h+1))
  obtain ⟨t,x,odd,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd p.ne' 2 (by decide)
  apply precision_mono pos e odd
  · rw [add_comm k,pow_add 2,mul_assoc,grow_scale]
    exact dvd_mul_of_dvd_right ⟨x,e⟩ _
  · rw [grow_scale,grow_scale,pow_add 2]
    exact (show 2^k ≡ 2^k*2^period h [MOD 3^(h+1)] by
      simpa only [mul_one] using (power_returns h).symm.mul_left (2^k)).mul_right _


/-- A complete check for a proposed upper bound on the inverse time. -/
theorem cover_iff_finite (hd : 0 < d) :
    CoverAll d t ↔ ∀ x < 3^d, ¬3 ∣ x →
      ∃ y < 2^t, orbit shortcut t y = x ∧ oddSteps t y = d := by
  constructor
  · intro c x low u
    obtain ⟨y,p⟩ := c x u
    obtain ⟨a,b,_⟩ := shortcut_digit_split t y
    rw [p.2] at a
    rw [p.1,p.2,Nat.mod_eq_of_lt low] at b
    exact ⟨_,Nat.mod_lt _ (Nat.two_pow_pos _),b,a⟩
  · intro c x u
    have unit : ¬3 ∣ x%3^d := by
      intro dv
      have a : 3 ∣ 3^d := dvd_pow_self _ hd.ne'
      exact u ((Nat.div_add_mod x (3^d)) ▸ dvd_add (dvd_mul_of_dvd_left a _) dv)
    obtain ⟨y,_,hy,h⟩ := c _ (Nat.mod_lt x (Nat.pow_pos (by decide))) unit
    have p : Path t d y (x%3^d) := ⟨hy,h⟩
    obtain ⟨z,q,_⟩ := transplant p (Nat.mod_modEq x _)
    exact ⟨z,q⟩

theorem worst_one : worst 1 = 2 := by
  have h (t : ℕ) := (worst_le (d := 1) (t := t)).trans (cover_iff_finite (by decide))
  have a := (h 2).mpr (by decide +kernel)
  have b := mt (h 1).mp (by decide +kernel)
  omega

theorem worst_two : worst 2 = 6 := by
  have h (t : ℕ) := (worst_le (d := 2) (t := t)).trans (cover_iff_finite (by decide))
  have a := (h 6).mpr (by decide +kernel)
  have b := mt (h 5).mp (by decide +kernel)
  omega


/-- A period can strictly improve the error near the start. -/
theorem transient :
    defect 5 902 = 1486 ∧ defect 5 (2^162*902) ≤ 1243 := by
  have im : orbit grow 5 902 = 2^9*431 :=
    image_of_path (by unfold Path; decide +kernel)
  have eq := rightmost_eq 5 902
  rw [im] at eq
  have h := path_to_odd ((by decide : 0 < 902).trans_le (rightmost_ge 5 902)) eq
    (by decide)
  have b := grow_lower (rightmost 5 902) 5
  rw [eq] at b
  have e : rightmost 5 902 = 902 := by
    have c : ∀ j < 7, orbit shortcut 9 (902+j) = 431 → j = 0 := by decide +kernel
    have lo := rightmost_ge 5 902
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le lo
    rw [hj] at h
    have := c j (by omega) h.1
    omega
  refine ⟨by rw [defect,im,e]; rfl,?_⟩
  have a : orbit grow 5 391 = 2^11*47 :=
    image_of_path (by unfold Path; decide +kernel)
  have u : defect 5 391 ≤ 1243 := defect_le rfl (by rw [a]; decide)
  refine le_trans (transfer_defect (by decide : 0 < 391) (t := 11)
    (u.trans_lt (by decide)) ?_ ?_) u
  · rw [grow_scale]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by decide)) _
  · rw [a,grow_scale,im]
    decide +kernel

/-- The first error has no transient, even for a general start. -/
theorem defect_one (pn : 0 < n) : defect 1 n = orbit grow 1 n % 3 := by
  have a := finite_upper pn 1
  simp only [sum_range_succ,range_zero,sum_empty,zero_add,Nat.sub_self,
    pow_zero,one_mul,worst_one] at a
  have eq : orbit grow 1 n % 3 = defect 1 n % 3 := mod_defect 1 n
  rw [eq,Nat.mod_eq_of_lt (by omega)]

theorem powers_one (k : ℕ) : defect 1 (2^k) = if k%2 = 0 then 1 else 2 := by
  rw [defect_one (Nat.two_pow_pos _),grow_powers]
  have e : 2^(k+2) % 3 = 2^(k%2) % 3 := by
    have a := Nat.mod_add_div k 2
    rw [show k+2=k%2+2*(k/2+1) by omega,pow_add,pow_mul]
    exact (show 2^(k%2)* (2^2)^(k/2+1) ≡ 2^(k%2) [MOD 3] by
      simpa only [one_pow,mul_one] using
        ((show 2^2 ≡ 1 [MOD 3] by decide).pow (k/2+1)).mul_left (2^(k%2)))
  rw [show k+2*1=k+2 by omega,e]
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> rw [h] <;> decide

end
end Frontier
end ConjectureLab.Collatz
