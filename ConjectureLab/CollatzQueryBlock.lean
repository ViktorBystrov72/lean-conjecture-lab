module

public import ConjectureLab.CollatzQueryMarker

/-!
# Reset the binary clock at each endpoint

The output of a block determines its odd count. Conversely, the output
and odd count of a path determine whether it was a full block, apart
from the step from 1 to 2 just after the first visit.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Blocks

open Partners ResidueBounds Joint

variable {x y k d t j : ℕ}

def width (x : ℕ) := Nat.clog 2 x

def nextValue (x : ℕ) := orbit shortcut (width x) x

def digits (y : ℕ) := Nat.log 3 (2*y)

def Band (d y : ℕ) : Prop := 3^d < 2*y ∧ y ≤ 3^d ∧ ¬3 ∣ y

theorem width_slot (x : ℕ) : width x = slot x 0 := by simp [width,slot]

theorem width_eq (a : x ≤ 2^k) (b : 2^k < 2*x) : width x = k := by
  rw [width_slot]
  exact slot_unique (by simpa) (by simpa)

theorem width_bounds (p : 0 < x) : x ≤ 2^width x ∧ 2^width x < 2*x := by
  rw [width_slot]
  simpa using And.intro (slot_lower x 0) (slot_upper p 0)

theorem width_pos (p : 1 < x) : 0 < width x := by
  have h := (width_bounds (show 0 < x by omega)).1
  by_contra! e
  rw [Nat.eq_zero_of_le_zero e,pow_zero] at h
  omega

theorem next_pos (p : 0 < x) : 0 < nextValue x := shortcut_positive p _

theorem next_power (k : ℕ) : nextValue (2^k) = 1 := by
  have l : width (2^k) = k := width_eq le_rfl (by have := Nat.two_pow_pos k; omega)
  simpa only [nextValue,l,mul_one] using (halves k 1).1

theorem next_double (p : 0 < x) : nextValue (2*x) = nextValue x := by
  have h := width_bounds p
  have e : width (2*x) = width x+1 := width_eq (by rw [pow_succ']; omega)
    (by rw [pow_succ']; omega)
  rw [nextValue,e,orbit,(Flux.even_rule _).1]
  rfl

theorem band (p : 0 < x) : Band (oddSteps (width x) x) (nextValue x) := by
  have b : 3^oddSteps (width x) x < 2*nextValue x := by
    simpa only [update,endpoint,← width_slot,pow_zero,one_mul,nextValue] using
      endpoint_lower p 0
  rcases (width_bounds p).1.eq_or_lt with a|a
  · have e : nextValue x = 1 := by
      exact (congrArg nextValue a).trans (next_power _)
    rw [e]
    exact ⟨by rwa [e] at b,Nat.one_le_pow _ _ (by decide),by decide⟩
  have h : nextValue x < 3^oddSteps (width x) x := by
    simpa only [mul_one,nextValue] using shortcut_block_lt (v:=1) (by simpa using a)
  have z : 0 < oddSteps (width x) x := by
    by_contra! l
    rw [Nat.eq_zero_of_le_zero l,pow_zero] at h
    have := next_pos p
    omega
  exact ⟨b,h.le,unit_target z⟩

theorem Band.read (b : Band d y) : digits y = d :=
  Nat.log_eq_of_pow_le_of_lt_pow b.1.le (by
    rw [pow_succ]
    have := b.2.1
    have : 0 < 3^d := by positivity
    omega)

theorem read (p : 0 < x) : oddSteps (width x) x = digits (nextValue x) :=
  (band p).read.symm

theorem path (p : 0 < x) : Path (width x) (digits (nextValue x)) x (nextValue x) :=
  ⟨rfl,read p⟩

theorem upper_half (h : Path k d x y) (b : 3^d < 2*y) : 2^k ≤ 2*x := by
  cases k with
  | zero =>
    obtain ⟨rfl,rfl⟩ := h
    simp only [orbit,oddSteps,pow_zero] at *
    omega
  | succ k =>
    by_contra! neg
    rw [pow_succ'] at neg
    have a : orbit shortcut k x < 3^oddSteps k x := by
      simpa only [mul_one] using shortcut_block_lt (v:=1) (s:=k) (m:=x)
        (by rw [mul_one]; omega)
    rw [← h.1,← h.2,shortcut_orbit_add k 1,oddSteps_add k 1] at b
    simp only [orbit,oddSteps,zero_add,shortcut,pow_add] at b
    split at b <;> norm_num at b <;> omega

theorem width_of_path (h : Path k d x y) (b : Band d y)
    (exception : y ≠ 2 ∨ x ≠ 2^(k-1)) : width x = k := by
  have u := lower_factor x k
  rw [h.1,h.2] at u
  have l : x ≤ 2^k := le_of_mul_le_mul_right
    (u.trans (Nat.mul_le_mul_left _ b.2.1)) (by positivity : 0 < 3^d)
  apply width_eq l
  refine (upper_half h b.1).lt_of_ne ?_
  intro e
  cases k with
  | zero => rw [pow_zero] at e; omega
  | succ k =>
    rw [pow_succ'] at e
    have q : x = 2^k := by omega
    have v := h.1
    rw [q,shortcut_orbit_add,show orbit shortcut k (2^k) = 1 by
      simpa using (halves k 1).1] at v
    exact exception.elim (fun a => a v.symm) (fun a => a q)

end Blocks
end ConjectureLab.Collatz
