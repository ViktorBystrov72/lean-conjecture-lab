module

public import ConjectureLab.CollatzShortScan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Identifying the source of a strict improvement

A competitor need not be optimal, have short gaps, or even start odd.
Remove any initial halvings only after the last odd input is exposed.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Histories

open Partners Frontier Savings DyadicMin

variable {p q D E d e g x y z u v w s : ℕ}

/-- The two residue classes of short nineteen-gap prefixes with no
winning continuation. -/
def Blocked (x : ℕ) : Prop :=
  x ≡ 389087225 [MOD 2^33] ∨ x ≡ 3680763897 [MOD 2^32]

theorem split_rival (b : Path s (d+1) u v) (o : ¬2 ∣ v) :
    ∃ i w e, Path i d u w ∧ ¬2 ∣ w ∧ 0 < e ∧ 3*w+1 = 2^e*v ∧ s = i+e := by
  have pos : 0 < u := by
    by_contra! h
    have a := image_of_path b
    rw [show u = 0 by omega,zero_image] at a
    exact (Nat.mul_pos (Nat.two_pow_pos s) (show 0 < v by omega)).ne a
  obtain ⟨i,w,r⟩ := read_exists pos d
  obtain ⟨e,a,odd,f⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show 3*w+1 ≠ 0 by omega) 2 (by decide)
  have h : 0 < e := by
    by_contra! l
    rw [show e = 0 by omega,pow_zero,one_mul] at f
    have := r.2
    omega
  obtain ⟨rfl,rfl⟩ := odd_pow_unique o odd
    ((image_of_path b).symm.trans (read_next r f odd).1)
  exact ⟨_,_,_,path_to_odd pos r.1 r.2,r.2,h,f,rfl⟩

theorem exceptional_source (a : exceptional p q D E)
    (h : p*z = 3^19*y+E) (f : 3*x+1 = 4*y) : Blocked x := by
  have eq : 4*p*z = 3^20*x + (4*E+3^19) := by
    linarith only [h,f]
  rcases a.2.2 with ⟨⟨i,rfl⟩,rfl⟩ | ⟨⟨i,rfl⟩,rfl⟩
  · left
    apply Nat.ModEq.cancel_left_of_coprime (c := 3^20) (by decide)
    apply Nat.ModEq.add_right_cancel' (4*6558925639+3^19)
    rw [← eq]
    exact (Nat.modEq_zero_iff_dvd.mpr ⟨i*z,by ring⟩).trans (by decide)
  right
  apply Nat.ModEq.cancel_left_of_coprime (c := 3^20) (by decide)
  apply Nat.ModEq.add_right_cancel' (4*6014141255+3^19)
  rw [← eq]
  exact (Nat.modEq_zero_iff_dvd.mpr ⟨i*z,by ring⟩).trans (by decide)

/-- In a strict improvement the first gaps must be 2 and 1, respectively.
The unpadded rival is exactly (x-1)/8. -/
theorem last_forces (a : scan 1 p q D (3^19) E = true)
    (r : p*v = q*y+D) (pos : 0 < p) (aff : p*z = 3^19*y+E)
    (h : g = 1 ∨ g = 2) (f : 3*x+1 = 2^g*y) (l : 0 < e)
    (j : 3*w+1 = 2^e*v) (win : (2^g*p)*w < (2^e*q)*x) :
    Blocked x ∧ (2^g*p)*w + 2^e*q = (2^e*q)*x := by
  have gap : 2^e*(2^g*D+q) < 2^g*p := by
    linarith only [congrArg (fun i => 2^e*2^g*i) r,congrArg (fun i => 2^e*q*i) f,
      congrArg (fun i => 2^g*p*i) j,win]
  have lo : 2 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < 2) l
  rw [scan,decide_eq_true_eq] at a
  rcases a with safe|special
  · have b := Nat.mul_le_mul_right (2^g*D+q) lo
    rcases h with rfl|rfl <;> norm_num at b gap <;> omega
  have hp := special.1
  have hd := special.2.1
  have adj : 4*v = y+1 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < q by omega)
    rw [hp,hd] at r
    linarith only [r]
  have first : e = 1 := by
    by_contra h'
    have hi : 4 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ e)
    have b := Nat.mul_le_mul_right (2^g*D+q) hi
    rcases h with rfl|rfl <;> norm_num at b gap <;> omega
  subst e
  rcases h with rfl|rfl
  · norm_num at f j
    omega
  norm_num at f j ⊢
  refine ⟨exceptional_source special aff f,?_⟩
  rw [hp,show x = 8*w+1 by omega]
  ring

end ConjectureLab.Collatz.Histories
