module

public import ConjectureLab.CollatzTiltUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prescribing both odd and even counts on a complete binary class
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

open Fusion (Run)

variable {D : ℕ}

theorem extend_count (a : t ≤ d) (c : d ≤ s) (x : ℕ) :
    ∃ z, oddSteps (t+s) (2^t*z+x) = d := by
  let k := d-oddSteps t x
  have u := oddSteps_le t x
  have e : k ≤ s := by unfold k; omega
  have g : oddSteps s (2^(s-k)*(2^k-1)) = k := by
    have h := oddSteps_add (s-k) k (2^(s-k)*(2^k-1))
    rwa [Nat.sub_add_cancel e,(halves _ _).1,(halves _ _).2,Positions.all_odd,zero_add] at h
  obtain ⟨z,l⟩ := Fusion.select (oddSteps t x) (orbit shortcut t x) s (2^(s-k)*(2^k-1))
  refine ⟨z,?_⟩
  rw [oddSteps_add,oddSteps_affine,orbit_shortcut_affine,counts_mod l,g]
  exact Nat.add_sub_of_le (u.trans a)

theorem set_counts (g : Run t x D) (a : t ≤ d) (c : t ≤ w) :
    ∃ y < 2^(d+w), y ≡ x [MOD 2^t] ∧
      ∀ m, m ≡ y [MOD 2^(d+w)] → Run (d+w) m D ∧ oddSteps (d+w) m = d := by
  obtain ⟨z,h⟩ := extend_count a (by omega : d ≤ d+w-t) x
  rw [Nat.add_sub_of_le (by omega : t ≤ d+w)] at h
  let y := (2^t*z+x)%2^(d+w)
  have v : y ≡ 2^t*z+x [MOD 2^(d+w)] := Nat.mod_modEq _ _
  have e : y ≡ x [MOD 2^t] :=
    (v.of_dvd (pow_dvd_pow 2 (by omega))).trans Nat.ModEq.modulus_mul_add
  refine ⟨y,Nat.mod_lt _ (Nat.two_pow_pos _),e,?_⟩
  intro m l
  exact ⟨((g.congr e).next (by omega : t ≤ d+w)).congr l,(counts_mod (l.trans v)).trans h⟩

theorem prescribed (p : 0 < q) (e : threshold q ≤ n) (u : b ≤ n) (l : r < 2^b)
    (a : n^(q+1) ≤ d^q) (c : n^(q+1) ≤ w^q) :
    ∃ y < 2^(d+w), y%2^b = r ∧ ∀ x, x ≡ y [MOD 2^(d+w)] →
      Run (d+w) x (2^n-1) ∧ oddSteps (d+w) x = d := by
  obtain ⟨t,h,g,v⟩ := uniform p e
  obtain ⟨x,_,i,f⟩ := v b u r l
  obtain ⟨y,m,k,s⟩ := set_counts (f x (Nat.ModEq.refl _))
    ((Nat.pow_le_pow_iff_left p.ne').mp (g.trans a))
    ((Nat.pow_le_pow_iff_left p.ne').mp (g.trans c))
  exact ⟨y,m,Eq.trans (k.of_dvd (pow_dvd_pow 2 (u.trans h))) i,s⟩

end
end ConjectureLab.Collatz.Tilt
