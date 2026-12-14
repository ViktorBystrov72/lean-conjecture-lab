module

public import ConjectureLab.CollatzPartnerMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Recovering a time bound from a small affine error

An odd shortcut after time t adds at least 2^t to the restored
numerator. This gives a necessary time bound even when the original
path was given only by its odd count.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Frontier
open Finset

noncomputable section

open Partners

variable {n d y t x v z : ℕ}

def defect (d n : ℕ) : ℕ := orbit grow d n - 3^d * rightmost d n

theorem defect_eq (d n : ℕ) :
    orbit grow d n = 3^d*rightmost d n + defect d n := by
  have h := grow_lower (rightmost d n) d
  rw [rightmost_eq] at h
  unfold defect
  omega

theorem defect_le (eq : orbit grow d y = orbit grow d n)
    (b : orbit grow d n ≤ 3^d*y + x) : defect d n ≤ x := by
  have m := Nat.mul_le_mul_left (3^d) (le_rightmost eq)
  unfold defect
  omega

private theorem strict_growth (pos : 0 < n) (hd : 0 < d) :
    3^d*n + 1 ≤ orbit grow d n := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have gt : 3*n < grow n := by
    rw [grow,ite_eq_right pos.ne']
    exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
  rw [orbit,pow_succ,mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_left gt (Nat.pow_pos (by decide))).trans_le
    (grow_lower (grow n) a)

/-- The first t shortcut inputs must already include all d odd inputs. -/
theorem count_of_small (pos : 0 < y) (low : orbit grow d y < 3^d*y + 2^t) :
    d ≤ oddSteps t y := by
  by_contra! lt
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_lt lt
  have e : d = oddSteps t y + (a+1) := by omega
  have h := strict_growth (d := a+1) (shortcut_positive pos t) (by omega)
  have j := Nat.mul_le_mul_left (3^(a+1)) (shortcut_envelope t y).1
  rw [e,grow_add,restore,grow_scale,pow_add] at low
  linarith only [low,j,Nat.mul_le_mul_left (2^t) h]

theorem path_of_small (pos : 0 < y) (low : orbit grow d y < 3^d*y + 2^t) :
    ∃ r ≤ t, oddSteps r y = d := by
  have enough := count_of_small pos low
  obtain ⟨r,s,h,p⟩ := oddSteps_suffix (r := t) (m := y)
    (Nat.sub_le (oddSteps t y) d)
  have a := oddSteps_add r s y
  rw [← h,p] at a
  exact ⟨r,by omega,by omega⟩

/-- Divisibility allows the path to use exactly the stated time. -/
theorem cut (pos : 0 < n) (low : defect d n < 2^t) (eq : orbit grow d n = 2^t*x) :
    Path t d (rightmost d n) x := by
  have ok := pos.trans_le (rightmost_ge d n)
  have e := rightmost_eq d n
  have b : orbit grow d (rightmost d n) < 3^d*rightmost d n + 2^t := by
    rw [e,defect_eq d n]
    omega
  obtain ⟨r,hr,h⟩ := path_of_small ok b
  have c : orbit shortcut r (rightmost d n) = 2^(t-r)*x := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos r)
    rw [← restore,h,e,eq,← Nat.mul_assoc,← pow_add,Nat.add_sub_of_le hr]
  have p : Path r d (rightmost d n) (2^(t-r)*x) := ⟨c,h⟩
  simpa only [Nat.add_sub_of_le hr,Nat.add_zero] using p.join (halves (t-r) x)


/-- The offset of a fixed parity pattern depends on the low binary
digits of the start and survives any change of the high digits. -/
theorem transplant (p : Path t d y x) (same : x ≡ v [MOD 3^d]) :
    ∃ z, Path t d z v ∧ 2^t*v + 3^d*y = 2^t*x + 3^d*z := by
  let r := y % 2^t
  obtain ⟨low,rem,high⟩ := shortcut_digit_split t y
  rw [p.2] at low
  rw [p.1,p.2] at rem high
  change x%3^d = v%3^d at same
  refine ⟨2^t*(v/3^d)+r,⟨?_,?_⟩,?_⟩
  · unfold r
    rw [orbit_shortcut_affine,low,rem,same,Nat.div_add_mod]
  · unfold r
    rw [oddSteps_affine,low]
  · have a : 2^t*(x/3^d)+r = y := by rw [← high]; exact Nat.div_add_mod _ _
    have b : 3^d*(x/3^d)+v%3^d = x := by rw [← same,Nat.div_add_mod]
    linarith only [congrArg (fun i => 3^d*i) a,congrArg (fun i => 2^t*i) b,
      congrArg (fun i => 2^t*i) (Nat.div_add_mod v (3^d))]

theorem image_of_path (p : Path t d y x) : orbit grow d y = 2^t*x := by
  have h := restore t y
  rwa [p.1,p.2] at h

end
end Frontier
end ConjectureLab.Collatz
