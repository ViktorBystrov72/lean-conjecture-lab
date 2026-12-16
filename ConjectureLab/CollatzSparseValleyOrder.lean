module

public import ConjectureLab.CollatzSparseValleyMediants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Ternary comparisons on a Farey ray

On a closed walk with the slope of the lower endpoint, the
order of two vertices multiplied by powers of three is given
by integer counters unless those counters tie. Ties can arise
only at lags divisible by the reduced denominator. The period
itself may be a multiple of the reduced denominator.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

section

variable {F : Farey} {s p i x y u k z A B : ℕ}

theorem Farey.Valid.resonance (e : F.Valid) (tie : u*F.q=s*F.a+B*F.q) :
    F.q ∣ s := by
  have h : F.q ∣ s*F.a := (Nat.dvd_add_iff_left (dvd_mul_left F.q B)).mpr
    (by rw [← tie]; exact dvd_mul_left _ _)
  have g : F.q ∣ F.r*(s*F.a) := dvd_mul_of_dvd_right h F.r
  refine (Nat.dvd_add_iff_right g).mpr ?_
  refine ⟨s*F.b,?_⟩
  have d := congrArg (fun m => s*m) e.det
  linarith only [d]

theorem Farey.Valid.step_up (e : F.Valid) (px : 0 < x) (ps : 0 < s)
    (short : s < F.q+F.r)
    (more : s*F.a+B*F.q < (oddSteps s x+A)*F.q) :
    3^B*x < 3^A*orbit shortcut s x := by
  have gb : B < oddSteps s x+A := Nat.lt_of_mul_lt_mul_right
    ((Nat.le_add_left _ _).trans_lt more)
  obtain ⟨w,eq⟩ := Nat.exists_eq_add_of_le gb.le
  rw [eq,add_mul] at more
  have hi := e.up (u:=w) ps short (by omega)
  have h : 2^s*3^B < 3^(oddSteps s x+A) := by
    rw [eq,pow_add,mul_comm (3^B)]
    exact Nat.mul_lt_mul_of_pos_right hi (by positivity)
  apply Nat.lt_of_mul_lt_mul_left (a:=2^s)
  calc
    _ = 2^s*3^B*x := by ring
    _ < 3^(oddSteps s x+A)*x := Nat.mul_lt_mul_of_pos_right h px
    _ = 3^A*(3^oddSteps s x*x) := by rw [pow_add]; ring
    _ ≤ 3^A*(2^s*orbit shortcut s x) :=
      Nat.mul_le_mul_left _ (by rw [evaluate]; exact Nat.le_add_right _ _)
    _ = _ := by ring

theorem Farey.Valid.step_down (e : F.Valid) (px : 0 < x)
    (loop : orbit shortcut p x=x) (ray : oddSteps p x*F.q=p*F.a)
    (short : p < F.q+F.r) (sp : s < p)
    (less : (oddSteps s x+A)*F.q < s*F.a+B*F.q) :
    3^A*orbit shortcut s x < 3^B*x := by
  obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le sp.le
  rw [eq,shortcut_orbit_add] at loop
  rw [eq,oddSteps_add] at ray
  have v := e.step_up (shortcut_positive px s) (s:=j) (A:=B) (B:=A)
    (by omega) (by omega) (by linarith only [ray,less])
  rwa [loop] at v

theorem Farey.Valid.order (e : F.Valid) (px : 0 < x)
    (loop : orbit shortcut p x=x) (ray : oddSteps p x*F.q=p*F.a)
    (short : p < F.q+F.r) (ps : 0 < s) (sp : s < p) (A B : ℕ) :
    ((oddSteps s x+A)*F.q < s*F.a+B*F.q ∧ 3^A*orbit shortcut s x < 3^B*x) ∨
    (s*F.a+B*F.q < (oddSteps s x+A)*F.q ∧ 3^B*x < 3^A*orbit shortcut s x) ∨
    ((oddSteps s x+A)*F.q = s*F.a+B*F.q ∧ F.q ∣ s) := by
  rcases lt_trichotomy ((oddSteps s x+A)*F.q) (s*F.a+B*F.q) with lo|tie|hi
  · exact .inl ⟨lo,e.step_down px loop ray short sp lo⟩
  · exact .inr (.inr ⟨tie,e.resonance tie⟩)
  exact .inr (.inl ⟨hi,e.step_up px ps (sp.trans short) hi⟩)

theorem rotated_ray (loop : orbit shortcut p x=x) (ray : oddSteps p x*F.q=p*F.a) (i : ℕ) :
    orbit shortcut p (orbit shortcut i x) = orbit shortcut i x ∧
      oddSteps p (orbit shortcut i x)*F.q=p*F.a := by
  have h := oddSteps_add i p x
  rw [add_comm i p,oddSteps_add,loop] at h
  exact ⟨by rw [← shortcut_orbit_add,add_comm,shortcut_orbit_add,loop],
    by rw [show oddSteps p (orbit shortcut i x) = oddSteps p x by omega]; exact ray⟩

theorem Minimum.order (e : Minimum z p) (few : ABC.valleys p z ≤ k)
    (ok : F.Valid) (short : p < F.q+F.r) (high : k*F.q ≤ z)
    (i : ℕ) (ps : 0 < s) (sp : s < p) (nd : ¬F.q ∣ s) (A B : ℕ) :
    let y := orbit shortcut i z
    ((oddSteps s y+A)*F.q < s*F.a+B*F.q ∧ 3^A*orbit shortcut s y < 3^B*y) ∨
      (s*F.a+B*F.q < (oddSteps s y+A)*F.q ∧ 3^B*y < 3^A*orbit shortcut s y) := by
  obtain ⟨loop,ray⟩ := rotated_ray e.loop (e.ray few ok short high) i
  rcases ok.order (shortcut_positive e.pos i) loop ray short ps sp A B with lo|hi|tie
  · exact .inl lo
  · exact .inr hi
  exact False.elim (nd tie.2)

theorem Minimum.prefix_ray (e : Minimum z p) (few : ABC.valleys p z ≤ k)
    (ok : F.Valid) (short : p < F.q+F.r) (high : k*F.q ≤ z)
    (sp : s ≤ p) : s*F.a ≤ oddSteps s z*F.q := by
  have ray := e.ray few ok short high
  rcases sp.lt_or_eq with lt|rfl
  · by_contra! bad
    have u := ok.step_down e.pos e.loop ray short lt (A:=0) (B:=0) (by simpa using bad)
    simp only [pow_zero,one_mul] at u
    exact (e.least _ lt.le).not_gt u
  exact ray.ge

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
