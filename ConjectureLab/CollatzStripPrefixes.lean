module

public import ConjectureLab.CollatzStripCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A proper ternary prefix in the actual trajectory

At a fixed displacement p, a proper copy of the digits of x at the
start of the ternary expansion of T^p x is exactly strip membership
for one u. No optional move occurs in this test.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace PrefixForest
open Finset

noncomputable section

open Choices Partners Savings Frontier Markers Separation Tally

variable {p u x y z k a b r s t : ℕ}

def Prefix (p x : ℕ) := ∃ r > 0, path x p / 3^r = x

theorem cut_digits (px : 0<x) (f : Read u x k y) (lt : k < p) :
    u < oddSteps p x ∧ path x p / 3^(oddSteps p x-u) = y / 2^(p-k) := by
  have g := path_to_odd px f.1 f.2
  obtain ⟨s,e⟩ : ∃ s, p=k+(s+1) := ⟨p-k-1,by omega⟩
  rw [e,path,oddSteps_add,g.2,g.1,shortcut_orbit_add,g.1,
    Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  refine ⟨?_,(shortcut_digit_split (s+1) y).2.2.symm⟩
  have o : y%2=1 := by have := f.2; omega
  simp [oddSteps,o]

theorem Strip.digits (h : Strip p u x) :
    u < oddSteps p x ∧ path x p / 3^(oddSteps p x-u) = x := by
  obtain ⟨k,y,f⟩ := read_exists h.pos u
  obtain ⟨count,q⟩ := cut_digits h.pos f (h.shorter f)
  exact ⟨count,q.trans (h.prefix f)⟩

theorem Strip.ternary (h : Strip p u x) : Prefix p x :=
  ⟨_,Nat.sub_pos_of_lt h.digits.1,h.digits.2⟩

theorem from_digits (px : 0<x) (lt : u < oddSteps p x)
    (q : path x p / 3^(oddSteps p x-u) = x) : Strip p u x := by
  obtain ⟨k,y,f⟩ := read_exists px u
  have small : k < p := by
    by_contra! le
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    have g := (path_to_odd px f.1 f.2).2
    rw [oddSteps_add] at g
    omega
  have d := (cut_digits px f small).2.symm.trans q
  have base := Nat.two_pow_pos (p-k)
  have hi : y < 2^(p-k)*(x+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul base).mp (by omega)
  have lo : 2^(p-k)*x < y := by
    have v := (Nat.le_div_iff_mul_le base).mp (le_of_eq d.symm)
    rw [mul_comm] at v
    refine lt_of_le_of_ne v fun eq => f.2 ?_
    rw [← eq]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have w : 2^p = 2^k*2^(p-k) := by rw [← pow_add,Nat.add_sub_of_le small.le]
  rw [Strip,w,mul_assoc,f.1,mul_assoc (2^k) _ (x+1)]
  exact ⟨Nat.mul_lt_mul_of_pos_left lo (by positivity),
    Nat.mul_lt_mul_of_pos_left hi (by positivity)⟩

theorem Prefix.depth (px : 0<x) (e : path x p / 3^r = x) : r ≤ oddSteps p x := by
  by_contra! lt
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lt.le
  have pos : 0<d := by omega
  have m := one_lt_pow₀ (by decide : 1<(3:ℕ)) pos.ne'
  rw [pow_add,← Nat.div_div_eq_div_mul,path,← (shortcut_digit_split p x).2.2] at e
  have g := (Nat.le_div_iff_mul_le (by positivity : 0<3^d)).mp e.symm.le
  exact (not_le_of_gt (lt_mul_of_one_lt_right px m)) (g.trans (Nat.div_le_self _ _))

theorem prefix_iff (px : 0<x) : Prefix p x ↔ ∃! u, Strip p u x := by
  constructor
  · rintro ⟨r,pr,e⟩
    have le := Prefix.depth px e
    have g := from_digits (p:=p) (u:=oddSteps p x-r) px (by omega)
      (by rw [show oddSteps p x-(oddSteps p x-r)=r by omega]; exact e)
    exact ⟨_,g,fun _ a => a.unique g⟩
  · rintro ⟨_,h,_⟩
    exact h.ternary

theorem Strip.strict (h : Strip p u x) :
    3^(oddSteps p x-u)*x < path x p := by
  obtain ⟨b,e⟩ := h.digits
  have a := (Nat.le_div_iff_mul_le (by positivity : 0<3^(oddSteps p x-u))).mp e.symm.le
  rw [mul_comm] at a
  refine lt_of_le_of_ne a fun eq => unit_target (show 0<oddSteps p x by omega) ?_
  rw [← show _ = orbit shortcut p x from eq]
  exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _

end
end PrefixForest
end ConjectureLab.Collatz
