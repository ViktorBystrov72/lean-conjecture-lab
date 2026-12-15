module

public import ConjectureLab.CollatzRouteTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lifting a simultaneous merger into the inverse path
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Partners Positions Fusion

variable {d r s z u X L D B T : ℕ}

theorem prefix_large (h : i < s) (g : 0 < z) (l : z ≤ m) (x : ℕ) :
    z < orbit shortcut i (2^s*m+x) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h.le
  rw [pow_add,mul_assoc,orbit_shortcut_affine]
  have q : 1 < 2^r := one_lt_pow₀ (by decide) (by omega)
  have e : z < 2^r*m :=
    l.trans_lt (by simpa using Nat.mul_lt_mul_of_pos_right q (g.trans_le l))
  exact e.trans_le ((Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_right _ _))

theorem prepare (h : Budget k d t) (a : ¬3 ∣ z) (p : x < 2^s) (q : oddSteps s x = k) :
    ∃ m ≥ z, Inverse t d (orbit shortcut s (2^s*m+x)) z := by
  let v := orbit shortcut s x
  have small : v < 3^k := by
    simpa only [q,mul_one] using shortcut_block_lt (s := s) (v := 1) (m := x) (by simpa)
  obtain ⟨y,g,_,room,u,_⟩ := h.arrival a v
  have e : y%3^k=v := Eq.trans g (Nat.mod_eq_of_lt small)
  have l : 2*z ≤ y/3^k := (Nat.le_div_iff_mul_le (by positivity)).mpr
    (by rw [mul_comm]; exact room)
  refine ⟨y/3^k,by omega,?_⟩
  rw [orbit_shortcut_affine,q,show orbit shortcut s x = y%3^k from e.symm,Nat.div_add_mod]
  exact u

theorem merge_to (h : Budget k d t) (a : ¬3 ∣ z) (p : x < 2^s)
    (q : oddSteps s x = k) (g : Run s x D) :
    ∃ y, y ≡ x [MOD 2^s] ∧
      ∀ i ≤ D, Higher (s+t) (k+d) (y+i) z := by
  obtain ⟨m,l,v⟩ := prepare h a p q
  refine ⟨2^s*m+x,Nat.ModEq.modulus_mul_add,?_⟩
  intro i hi
  obtain ⟨e,c⟩ := g.shift m i hi
  have r : Partners.Path s k (2^s*m+x+i) (orbit shortcut s (2^s*m+x)) :=
    ⟨e.symm,c.symm.trans ((oddSteps_affine _ _ _).trans q)⟩
  apply v.higher.prepend r
  intro j hj
  rw [add_assoc]
  exact prefix_large hj (by omega) l _

end
end ConjectureLab.Collatz.Route
