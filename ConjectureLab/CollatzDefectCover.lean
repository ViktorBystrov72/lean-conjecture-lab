module

public import ConjectureLab.CollatzDefectBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Inverse covers from one block of errors

A full interval with errors below a given power of two forces a path
for every unit target. It suffices to test consecutive doublings of
one supplied start. The threshold on the errors is strict.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Frontier
open Finset

noncomputable section

open Partners

variable {n x d b t : ℕ}

def Block (n b d t : ℕ) : Prop :=
  ∀ i < width d, defect d (2^(b+i)*n) < 2^t

def Tight (d t : ℕ) : Prop :=
  ∀ x : ℕ, ¬3 ∣ x → ∃ y, Path t d y x ∧ 2^t * x < 3^d*y + 2^t

def Supply (d t : ℕ) : Prop :=
  ∀ x : ℕ, ¬3 ∣ x → ∃ y, ¬3 ∣ y ∧ Path t d y x

theorem scale_unit (a : ¬3 ∣ x) (j : ℕ) : ¬3 ∣ 2^j*x := by
  intro h
  rcases Nat.prime_three.dvd_mul.mp h with u | u
  · have := Nat.prime_three.dvd_of_dvd_pow u
    omega
  · exact a u

/-- Lift a bound on an arbitrary interval to all sufficiently
divisible images, regardless of their starting values. -/
theorem Block.uniform (small : Block n b d t) (pn : 0 < n) (hd : 0 < d)
    (pos : 0 < x) (dv : 2^t ∣ orbit grow d x) : defect d x < 2^t := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨i,hi,a⟩ := visit h b (unit_image pn h) (unit_image pos h)
  have e : orbit grow (h+1) (2^(b+i)*n) ≡ orbit grow (h+1) x [MOD 3^(h+1)] := by
    rwa [grow_scale]
  have l := small i hi
  exact (transfer_defect (Nat.mul_pos (Nat.two_pow_pos _) pn) l dv e).trans_lt l

theorem Block.tight (small : Block n b d t) (pn : 0 < n) (hd : 0 < d) :
    Tight d t := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  intro x u
  obtain ⟨i,_,a⟩ := visit h 0 (unit_image pn h) u
  rw [zero_add] at a
  let m := 2^(t+i)*n
  let v := 2^i*orbit grow (h+1) n
  have mp : 0 < m := Nat.mul_pos (Nat.two_pow_pos _) pn
  have e : orbit grow (h+1) m = 2^t*v := by unfold m v; rw [grow_scale,pow_add,mul_assoc]
  have l := small.uniform pn hd mp ⟨v,e⟩
  obtain ⟨z,q,off⟩ := transplant (cut mp l e) a
  refine ⟨z,q,?_⟩
  have eq := defect_eq (h+1) m
  rw [e] at eq
  simp only [Nat.succ_eq_add_one,v] at off l eq ⊢
  omega

theorem Tight.uniform (h : Tight d t) (pn : 0 < n) (hd : 0 < d)
    (dv : 2^t ∣ orbit grow d n) : defect d n < 2^t := by
  obtain ⟨x,eq⟩ := dv
  have unit : ¬3 ∣ x := fun a => unit_at pn hd (eq.symm ▸ dvd_mul_of_dvd_right a _)
  obtain ⟨y,p,b⟩ := h x unit
  have e := (image_of_path p).trans eq.symm
  have a := Nat.mul_le_mul_left (3^d) (le_rightmost e)
  have r := defect_eq d n
  rw [eq] at r
  omega

theorem Tight.block (h : Tight d t) (pn : 0 < n) (hd : 0 < d) (le : t ≤ b) :
    Block n b d t := by
  intro i _
  apply h.uniform (Nat.mul_pos (Nat.two_pow_pos _) pn) hd
  rw [grow_scale]
  exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) _

theorem block_iff (pn : 0 < n) (hd : 0 < d) (le : t ≤ b) :
    Block n b d t ↔ Tight d t :=
  ⟨fun h => h.tight pn hd,fun h => h.block pn hd le⟩

/-- Removing the first odd input makes the remaining start a unit.
Padding restores the clock, including when d is zero. -/
theorem Tight.supply (h : Tight (d+1) t) : Supply d t := by
  intro x u
  obtain ⟨y,p,_⟩ := h x u
  obtain ⟨r,s,eq,c⟩ := oddSteps_suffix (show d ≤ oddSteps t y by rw [p.2]; omega)
  have cnt := oddSteps_add r s y
  rw [← eq,p.2,c] at cnt
  have unit := unit_target (t := r) (x := y) (by omega)
  have v : Path s d (orbit shortcut r y) x := by
    refine ⟨?_,c⟩
    rw [← shortcut_orbit_add,← eq,p.1]
  exact ⟨_,scale_unit unit r,eq.symm ▸ v.pad r⟩

end
end Frontier
end ConjectureLab.Collatz
