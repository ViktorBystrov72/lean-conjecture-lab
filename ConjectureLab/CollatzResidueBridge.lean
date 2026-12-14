module

public import ConjectureLab.CollatzInverseSavings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Reaching an arbitrary unit from a prescribed low binary block

After the low block, allow exactly one more odd input. Its position
can be chosen to attain any target prime to three as soon as the
available length covers a full period modulo the next power of three.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Savings
open Finset

noncomputable section

open Partners Frontier

variable {s a v r c k y : ℕ}

private theorem position (u : ¬3 ∣ v) (a b s : ℕ) :
    ∃ k < period a, 3*b + 2^k ≡ 2^s*v [MOD 3^(a+1)] := by
  obtain ⟨i,_,e⟩ := Routing.mod_solve (a+1) 1 (3*b) (by simp) (2^s*v)
  rw [one_mul] at e
  have p : ¬3 ∣ i := by
    intro h
    have g := Nat.ModEq.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero a)) e
    exact scale_unit u s (Nat.modEq_zero_iff_dvd.mp (g.symm.trans
      (Nat.modEq_zero_iff_dvd.mpr (by omega))))
  obtain ⟨k,l,h⟩ := visit a 0 (show ¬3 ∣ 1 by decide) p
  rw [zero_add,mul_one] at h
  exact ⟨_,l,(h.add_left _).trans e⟩

private theorem single_path {e : ℕ} (h : 3*y+1 = 2^(e+1)*v) :
    Path (e+1) 1 y v := by
  rw [pow_succ',mul_assoc] at h
  have odd : y%2=1 := by omega
  have p : Path 1 1 y (2^e*v) := by simp [Path,orbit,shortcut,oddSteps,odd,h]
  simpa only [Nat.one_add,add_zero] using p.join (halves e v)

/-- The input to this suffix can have any prescribed residue modulo
3^a, including one divisible by three. -/
theorem one_more (u : ¬3 ∣ v) (l : period a ≤ s) (b : ℕ) :
    ∃ z, Path s 1 z v ∧ z ≡ b [MOD 3^a] := by
  obtain ⟨k,lt,h⟩ := position u a b s
  obtain ⟨e,rfl⟩ : ∃ e, s = k+(e+1) := ⟨s-k-1,by omega⟩
  rw [pow_add 2,mul_assoc] at h
  have g := Nat.ModEq.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero a)) h
  have g' : 2^k * 1 ≡ 2^k*(2^(e+1)*v) [MOD 3] := by
    rw [mul_one]
    exact (show 2^k ≡ 3*b+2^k [MOD 3] from (Nat.mul_add_mod _ _ _).symm).trans g
  have q := Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow_right k
    (show Nat.Coprime 3 2 by decide)) g'
  change 1 = (2^(e+1)*v)%3 at q
  let y := 2^(e+1)*v/3
  have eq : 3*y+1 = 2^(e+1)*v := by unfold y; omega
  refine ⟨2^k*y,(single_path eq).pad k,?_⟩
  rw [← eq,mul_add,mul_one,mul_left_comm (2^k) 3,pow_succ' 3] at h
  exact (Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0)
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl (2^k)) h)).symm

/-- Hit the fixed endpoint at the exact time r+s. The starting
integer is in the requested binary class, and its high digits
after discarding r+s digits depend only on v and the odd count. -/
theorem bridge (u : ¬3 ∣ v) (hc : c < 2^r) (l : period (oddSteps r c) ≤ s) :
    ∃ y, Path (r+s) (oddSteps r c+1) y v ∧ y%2^r = c ∧
      y/2^(r+s) = v/3^(oddSteps r c+1) := by
  obtain ⟨z,p,h⟩ := one_more u l (orbit shortcut r c)
  have small : orbit shortcut r c < 3^oddSteps r c := by
    simpa using shortcut_block_lt (s := r) (v := 1) (m := c) (by simpa)
  have eq : 3^oddSteps r c*(z/3^oddSteps r c)+orbit shortcut r c = z := by
    have hz : z%3^oddSteps r c = orbit shortcut r c :=
      Eq.trans h (Nat.mod_eq_of_lt small)
    have f := Nat.div_add_mod z (3^oddSteps r c)
    rwa [hz] at f
  let y := 2^r*(z/3^oddSteps r c)+c
  have h₁ : Path r (oddSteps r c) y z := by
    simp only [y,Path,orbit_shortcut_affine,oddSteps_affine,eq,and_self]
  have a := h₁.join p
  refine ⟨y,a,?_,?_⟩
  · exact (Nat.mul_add_mod _ _ _).trans (Nat.mod_eq_of_lt hc)
  · have b := (shortcut_digit_split (r+s) y).2.2
    rwa [a.1,a.2] at b

end
end Savings
end ConjectureLab.Collatz
