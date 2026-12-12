module

public import ConjectureLab.CollatzRateEndpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# How many initial halvings can be saved?

A witness factors an exact power of two out of an image without
leaving the range of the same iterate. At a positive input the largest
possible exponent is the difference of two shortcut times.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Savings
open Finset

noncomputable section

open Partners Frontier

variable {n m x y d t k j : ℕ}

open Classical in
/-- Time from a cheapest predecessor at this exact odd count.
Only values at targets prime to three are used. -/
def cost (d x : ℕ) := Nat.find (show ∃ t, ¬3 ∣ x → ∃ y, Path t d y x from
  ⟨worst d,worst_covers d x⟩)

theorem cost_spec (d : ℕ) (u : ¬3 ∣ x) : ∃ y, Path (cost d x) d y x := by
  classical
  exact Nat.find_spec (show ∃ t, ¬3 ∣ x → ∃ y, Path t d y x from
    ⟨worst d,worst_covers d x⟩) u

theorem cost_le (p : Path t d y x) : cost d x ≤ t := by
  classical
  exact Nat.find_min' (show ∃ s, ¬3 ∣ x → ∃ z, Path s d z x from
    ⟨worst d,worst_covers d x⟩) (fun _ => ⟨y,p⟩)

theorem cost_bound (d : ℕ) (u : ¬3 ∣ x) : cost d x ≤ worst d := by
  obtain ⟨_,p⟩ := worst_covers d x u
  exact cost_le p

theorem cost_congr (u : ¬3 ∣ x) (v : ¬3 ∣ y) (e : x ≡ y [MOD 3^d]) :
    cost d x = cost d y := by
  obtain ⟨_,p⟩ := cost_spec d u
  obtain ⟨_,q⟩ := cost_spec d v
  obtain ⟨_,a,_⟩ := transplant p e
  obtain ⟨_,b,_⟩ := transplant q e.symm
  exact Nat.le_antisymm (cost_le b) (cost_le a)

/-- Equivalently, some partner starts with at least k halvings
before its first odd input. The predicate also holds at zero. -/
def Can (d k n : ℕ) : Prop := ∃ y : ℕ, orbit grow d n = 2^k*orbit grow d y

theorem can_zero (d n : ℕ) : Can d 0 n := ⟨n,by rw [pow_zero,one_mul]⟩

theorem Can.down (h : Can d k n) (l : j ≤ k) : Can d j n := by
  obtain ⟨y,e⟩ := h
  exact ⟨2^(k-j)*y,by rw [grow_scale,← mul_assoc,← pow_add,Nat.add_sub_of_le l,e]⟩

theorem Can.later (h : Can d k n) (l : d ≤ t) : Can t k n := by
  obtain ⟨y,e⟩ := h
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  exact ⟨y,by rw [grow_add,grow_add d r y,e,grow_scale]⟩

theorem Can.scale (h : Can d k n) (i : ℕ) : Can d (i+k) (2^i*n) := by
  obtain ⟨y,e⟩ := h
  exact ⟨y,by rw [grow_scale,e,pow_add,mul_assoc]⟩

theorem Can.unscale (h : Can d (j+k) (2^j*n)) : Can d k n := by
  obtain ⟨y,e⟩ := h
  rw [grow_scale,pow_add,mul_assoc] at e
  exact ⟨y,Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) e⟩

theorem positive (pn : 0 < n) (d : ℕ) : 0 < orbit grow d n :=
  (Nat.mul_pos (Nat.pow_pos (by decide)) pn).trans_le (grow_lower n d)

theorem zero_image (d : ℕ) : orbit grow d 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simpa [orbit,grow] using ih

theorem source_pos (pn : 0 < n) (e : orbit grow d n = 2^k*orbit grow d y) :
    0 < y := by
  by_contra! le
  have h := positive pn d
  rw [e,show y=0 by omega,zero_image,mul_zero] at h
  omega

def Read (d n t x : ℕ) := orbit grow d n = 2^t*x ∧ ¬2 ∣ x

theorem read_exists (pn : 0 < n) (d : ℕ) : ∃ t x, Read d n t x := by
  obtain ⟨t,x,u,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (positive pn d).ne' 2 (by decide)
  exact ⟨t,x,e,u⟩

theorem Read.unit (r : Read d n t x) (pn : 0 < n) (hd : 0 < d) : ¬3 ∣ x :=
  fun u => unit_at pn hd (r.1.symm ▸ dvd_mul_of_dvd_right u _)

theorem Read.div_iff (r : Read d n t x) : 2^k ∣ orbit grow d n ↔ k ≤ t := by
  rw [r.1]
  refine ⟨fun a => ?_,fun h => dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 h) _⟩
  by_contra! lt
  have b := (Nat.pow_dvd_pow 2 (show t+1 ≤ k from lt)).trans a
  rw [pow_succ] at b
  exact r.2 ((Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos _)).mp b)

/-- The full saving is the original number of halvings minus the
minimum inverse time at the resulting odd target. -/
theorem Read.can_iff (r : Read d n t x) (pn : 0 < n) (hd : 0 < d) :
    Can d k n ↔ k + cost d x ≤ t := by
  constructor
  · rintro ⟨y,e⟩
    have l : k ≤ t := r.div_iff.mp ⟨orbit grow d y,e⟩
    have b : orbit grow d y = 2^(t-k)*x := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k)
      rw [← e,← mul_assoc,← pow_add,Nat.add_sub_of_le l,r.1]
    have := cost_le (path_to_odd (source_pos pn e) b r.2)
    omega
  · intro le
    obtain ⟨y,p⟩ := cost_spec d (r.unit pn hd)
    refine ⟨2^(t-(k+cost d x))*y,?_⟩
    rw [grow_scale,image_of_path p,← mul_assoc,← mul_assoc,← pow_add,← pow_add,
      show k+(t-(k+cost d x))+cost d x=t by omega,r.1]

theorem enough (pn : 0 < n) (hd : 0 < d)
    (dv : 2^(worst d+k) ∣ orbit grow d n) : Can d k n := by
  obtain ⟨t,x,r⟩ := read_exists pn d
  have := r.div_iff.mp dv
  have := cost_bound d (r.unit pn hd)
  exact (r.can_iff pn hd).mpr (by omega)

end
end Savings
end ConjectureLab.Collatz
