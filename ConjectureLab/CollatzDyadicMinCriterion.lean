module

public import ConjectureLab.CollatzDyadicMinAttain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reduction to odd starts minimizing their entire dyadic class
-/

@[expose] public section
namespace ConjectureLab.Collatz.DyadicMin

open Finset Filter Partners Frontier Savings Spectrum
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


theorem bottom_scale (i x : ℕ) : Bottom (2^i*x) ↔ Bottom x := by
  constructor
  · intro b k y s
    have a := s.scale i
    rw [mul_left_comm] at a
    have l := b a
    rw [mul_left_comm] at l
    exact Nat.le_of_mul_le_mul_left l (Nat.two_pow_pos _)
  intro b k y s
  rw [← mul_assoc,← pow_add] at s ⊢
  exact b s

theorem bottom_iff : Bottom n ↔ ∀ d, low d n = 2^(3*d)*n := by
  constructor
  · intro b d
    exact le_antisymm (left_self _ _) (b (low_same n d))
  intro h k y s
  obtain ⟨d,e⟩ := s
  rcases Nat.eq_zero_or_pos n with rfl|p
  · simp
  rw [grow_scale] at e
  have a := low_le p e.symm
  rw [h,mul_left_comm] at a
  exact Nat.le_of_mul_le_mul_left a (by positivity)

theorem power_bottom (i : ℕ) : Bottom (2^i) := by
  intro k y s
  rw [← pow_add] at s ⊢
  exact power_min s

theorem odd_bottom (o : ¬2 ∣ x) (b : Bottom x) (r : ReachesOne step x) : x = 1 := by
  have px : 0 < x := by omega
  obtain ⟨a,s,e⟩ := (reaches_iff_grow px).mp r
  have c : Same (2^(2*a)*x) (2^s) :=
    ⟨a,by rw [grow_scale,e,grow_powers,add_comm s,pow_add]⟩
  have l := b c
  have u := Minima.four_bound px a
  rw [e] at u
  rw [pow_mul,show (2:ℕ)^2=4 by rfl] at l
  have eq := le_antisymm l u
  have dv : x ∣ 2^s := eq ▸ dvd_mul_left _ _
  exact Nat.eq_one_of_dvd_coprimes ((Nat.prime_two.coprime_iff_not_dvd.mpr o).pow_left s)
    dv (Nat.dvd_refl x)

theorem miss_to_bottom (pn : 0 < n) (m : ¬ReachesOne step n) :
    ∃ x, 1 < x ∧ ¬2 ∣ x ∧ Bottom x ∧ ¬ReachesOne step x := by
  obtain ⟨k,y,py,a,b⟩ := floor_exists pn
  have f : ¬ReachesOne step y := by
    have v : ¬ReachesOne step (2^k*n) := by
      intro r
      exact m (reachesOne_of_shortcut_meeting
        (show orbit shortcut 0 n = orbit shortcut k (2^k*n) from (halves k n).1.symm) r)
    exact partner_miss (j := 0) (by positivity) v a
  obtain ⟨i,x,o,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd py.ne' 2 (by decide)
  have h := scale_miss f
  have ne : x ≠ 1 := fun e => h ⟨0,by rw [e]; rfl⟩
  exact ⟨x,by omega,o,(bottom_scale i x).mp b,h⟩

end
end ConjectureLab.Collatz.DyadicMin
