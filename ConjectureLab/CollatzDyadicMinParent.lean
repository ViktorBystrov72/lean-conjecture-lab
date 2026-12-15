module

public import ConjectureLab.CollatzDyadicMinUniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering the preceding ternary class and the last gap
-/

@[expose] public section
namespace ConjectureLab.Collatz.DyadicMin

open Finset Filter Partners Frontier Savings Spectrum
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


open SlopeLaw

theorem split_optimal (a : Optimal (d+1) s x y) (b : ¬2 ∣ y) :
    ∃ t z k, Extension d t x z k y ∧ s = t+k := by
  obtain ⟨t,z,r⟩ := read_exists (show 0 < x by have := a.odd; omega) d
  obtain ⟨k,w,o,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show 3*z+1 ≠ 0 by omega) 2 (by decide)
  have p : 0 < k := by
    by_contra! c
    rw [show k = 0 by omega,pow_zero,one_mul] at e
    have := r.2
    omega
  obtain ⟨rfl,rfl⟩ := odd_pow_unique b o
    ((image_of_path a.path).symm.trans (read_next r e o).1)
  exact ⟨_,_,_,⟨p,r,e,a⟩,rfl⟩

theorem parent_le (a : Extension d t x z k y) (b : Extension d s u v i w)
    (e : y ≡ w [MOD 3^(d+1)]) (l : y ≤ w) :
    z % 3^d = v % 3^d ∧ k = i := by
  obtain ⟨j,f⟩ := (Nat.modEq_iff_dvd' l).mp e
  have r : w = 3^(d+1)*j+y := by omega
  subst w
  have c := a.shift j
  obtain ⟨p,rfl⟩ := b.opt.unique c.opt
  obtain ⟨m,n⟩ := odd_pow_unique b.prefixRead.2 c.prefixRead.2
    (b.prefixRead.1.symm.trans c.prefixRead.1)
  exact ⟨by rw [n,Nat.mul_add_mod],by omega⟩

theorem parent_eq (a : Extension d t x z k y) (b : Extension d s u v i w)
    (e : y ≡ w [MOD 3^(d+1)]) : z % 3^d = v % 3^d ∧ k = i := by
  rcases le_total y w with l|l
  · exact parent_le a b e l
  have c := parent_le b a e.symm l
  exact ⟨c.1.symm,c.2.symm⟩

theorem clock_eq (h : 0 < d) (a : Optimal d t x z) : clock d (z%3^d) = t := by
  have u := unit_residue (z := z) h (by
    rw [← a.path.1]
    exact unit_target (by rw [a.path.2]; exact h))
  have c := (code h u).reduce h
  rw [anchor_mod (Nat.mod_lt _ (by positivity))] at c
  exact (c.unique (a.reduce h)).1

end
end ConjectureLab.Collatz.DyadicMin
