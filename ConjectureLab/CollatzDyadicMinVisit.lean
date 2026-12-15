module

public import ConjectureLab.CollatzDyadicMinLinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first power of two is exactly the first attained minimum on a convergent orbit
-/

@[expose] public section
namespace ConjectureLab.Collatz.DyadicMin

open Finset Filter Partners Frontier Savings Spectrum
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


theorem power_formula (e : orbit grow d n = 2^s) :
    low d n = 2^(d+s) := by
  have a := low_image d n
  rw [e,← pow_add] at a
  have b : orbit grow d (2^(d+s)) = 2^(3*d+s) := by
    rw [grow_powers,show d+s+2*d=3*d+s by omega]
  refine le_antisymm (left_le (by rw [b,grow_scale,e,← pow_add])) ?_
  exact power_min ⟨d,b.trans a.symm⟩

theorem power_attains (e : orbit grow d n = 2^s) : Attains n d := by
  intro k y a
  rw [power_formula e,← pow_add]
  have h := ((low_same n d).symm.scale k).trans (by
    rw [mul_left_comm (2^k)]
    exact a.scale (3*d))
  rw [power_formula e,← pow_add] at h
  exact power_min h

theorem attained_power (p : 0 < n) (r : ReachesOne step n) (a : Attains n d) :
    ∃ s, orbit grow d n = 2^s := by
  have l := low_pos p d
  obtain ⟨i,x,o,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd l.ne' 2 (by decide)
  have b := a.bottom
  rw [e,bottom_scale] at b
  have h : ReachesOne step x := by
    by_contra m
    have v : ¬ReachesOne step (low d n) := by
      rw [e]
      intro c
      exact m (reachesOne_of_shortcut_meeting
        (show orbit shortcut 0 x = orbit shortcut i (2^i*x) from (halves i x).1.symm) c)
    exact scale_miss (partner_miss (j := 0) l v (low_same n d).symm) r
  have c := odd_bottom o b h
  rw [c,mul_one] at e
  have f := (low_image d n).symm
  rw [e,grow_powers] at f
  have le : 3*d ≤ i+2*d := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    ⟨_,f.symm⟩
  refine ⟨i+2*d-3*d,Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (3*d)) ?_⟩
  rwa [← pow_add,Nat.add_sub_of_le le]

theorem attains_iff (p : 0 < n) (r : ReachesOne step n) :
    Attains n d ↔ ∃ s, orbit grow d n = 2^s :=
  ⟨attained_power p r,fun ⟨_,e⟩ => power_attains e⟩

end
end ConjectureLab.Collatz.DyadicMin
