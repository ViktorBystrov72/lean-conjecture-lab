module

public import ConjectureLab.CollatzIncrementEqual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# At most two consecutive equalities at every target prime to three
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

theorem min_retain (a : Optimal d t x z) (o : ¬2 ∣ z) : Retain d x :=
  ⟨a.odd,(optimal_iff a.odd ⟨image_of_path a.path,o⟩).mp a⟩

theorem small_second (r : Retain d y) (l : 0 < d) :
    orbit grow 2 y ≤ 9*y+7 := by
  have o := r.1
  have h : ¬8 ∣ 3*y+1 := by
    by_cases e : y=1
    · subst y; decide
    rw [← grow_odd (by omega : y%2=1)]
    exact short_first (d:=d-1) ⟨by omega,by rwa [Nat.sub_add_cancel l]⟩
  change grow (grow y) ≤ _
  rw [grow_odd (by omega : y%2=1)]
  by_cases b : 4 ∣ 3*y+1
  · rw [show 3*y+1=4*((3*y+1)/4) by omega,
      show grow (4*((3*y+1)/4)) = 4*grow ((3*y+1)/4) from grow_scale 1 2 _,
      grow_odd (by omega)]
    omega
  rw [show 3*y+1=2*((3*y+1)/2) by omega,grow_double,grow_odd (by omega)]
  omega

theorem third_odd (u : ¬3 ∣ z) (o : ¬2 ∣ z) : diff 2 z ≠ 0 := by
  intro e
  obtain ⟨x,a⟩ := opt_at (by decide : 0 < 3) u
  have b := extend_equal a (by decide) e
  have f := (image_of_path a.path).trans (image_of_path b.path).symm
  have p := a.odd
  have h := small_second (min_retain b o) (by decide)
  have g := increases (show 0 < x by omega) 1
  change 3*grow x < orbit grow 2 x at g
  rw [grow_odd (by omega : x%2=1)] at g
  have r := increases (show 0 < x by omega) 2
  rw [f] at r
  omega

theorem diff_shift (l : d < D) (z : ℕ) : diff d (3^D+z) = diff d z := by
  have h (k : ℕ) (a : k ≤ D) : correction k (3^D+z) = correction k z := by
    simpa only [← pow_add,Nat.add_sub_of_le a] using correction_shift k (3^(D-k)) z
  rw [diff,diff,h _ l,h _ l.le]

theorem third_change (u : ¬3 ∣ z) : diff 2 z ≠ 0 := by
  by_cases o : 2 ∣ z
  · rw [← diff_shift (by decide : 2 < 3)]
    exact third_odd (by norm_num; omega) (by norm_num; omega)
  exact third_odd u o

theorem no_three_odd (u : ¬3 ∣ z) (o : ¬2 ∣ z)
    (e : diff d z = 0) (f : diff (d+1) z = 0) (g : diff (d+2) z = 0) : False := by
  have l : 2 ≤ d := by
    by_contra h
    rcases (show d=0 ∨ d=1 by omega) with rfl|rfl
    · exact (first_change u).ne' e
    exact second_change u e
  obtain ⟨x,a⟩ := opt_at (show 0 < d+3 by omega) u
  have b := extend_equal a (by omega) g
  have c := extend_equal b (by omega) f
  have h := extend_equal c (by omega) e
  rw [← mul_assoc,← mul_assoc] at h
  rw [← mul_assoc] at c
  exact four_impossible (min_retain a o) (min_retain b o) (min_retain c o) (min_retain h o) l

theorem no_three (u : ¬3 ∣ z) (e : diff d z = 0) (f : diff (d+1) z = 0) :
    diff (d+2) z ≠ 0 := by
  intro g
  by_cases o : 2 ∣ z
  · have a := power_odd (d+3)
    have b : 3 ∣ 3^(d+3) := dvd_pow_self 3 (by omega)
    apply no_three_odd (z:=3^(d+3)+z) (d:=d) (by omega) (by omega)
    · rwa [diff_shift (by omega)]
    · rwa [diff_shift (by omega)]
    rwa [diff_shift (by omega)]
  exact no_three_odd u o e f g

end
end ConjectureLab.Collatz.Increments
