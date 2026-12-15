module

public import ConjectureLab.CollatzRouteOrdered
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common pair of clocks for every ternary class and every unit target
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Real

open Mixing
open scoped ComplexConjugate

variable {d r u : ℕ}

theorem offset_residue (ne : w ≠ []) (p : ¬3 ∣ y) (b : ℕ) :
    ∃ r v, r ≤ 1 ∧ v ≡ 1 [MOD 3] ∧ offset w r v ≡ y [MOD 3^(b+(3*w.length+1))] := by
  let r := if y%3 = 1 then 0 else 1
  let n := b+(3*w.length+1)
  obtain ⟨v,_,e⟩ := Routing.mod_solve n (2^r) (3^(3*w.length)) (Routing.pow32 _ _) y
  have t := List.length_pos_iff.mpr ne
  have f : (3^(3*w.length)+2^r*v)%3=y%3 :=
    e.of_dvd (dvd_pow_self _ (by unfold n; omega))
  have a : 3 ∣ 3^(3*w.length) := dvd_pow_self _ (by omega)
  have l : r ≤ 1 := by unfold r; split <;> decide
  refine ⟨r,v,l,?_,e⟩
  change v%3=1
  unfold r at f
  split at f <;> norm_num at f <;> omega

theorem Full.covers (f : Full b w) (ne : w ≠ []) (p : n ≤ 3*b) :
    Covers n (3*w.length+1) (width w+4) := by
  intro y hy
  obtain ⟨r,v,q,hv,e⟩ := offset_residue ne hy n
  obtain ⟨x,hx,z⟩ := f _ hv
  have h : 27^(b+w.length)*3 = 3^(3*(b+w.length)+1) := by
    rw [pow_succ,pow_mul]
    rfl
  rw [h] at z
  have v := z.of_dvd (pow_dvd_pow 3 (by omega : n+(3*w.length+1) ≤ 3*(b+w.length)+1))
  exact ⟨_,fixed_clock ne q x hx,((v.mul_left (2^r)).add_left (3^(3*w.length))).trans e⟩

theorem covered :
    ∃ C J : ℕ, ∀ b : ℕ, 128 ≤ b → ∃ w : List Bool,
      b ≤ w.length ∧ w.length ≤ C*b*(readout b)^J ∧ Full b w ∧
      Covers (3*b) (3*w.length+1) (width w+4) := by
  obtain ⟨C,J,h⟩ := small_cubes (by norm_num : (0:ℝ) < 1/13)
  refine ⟨C,J,?_⟩
  intro b p
  obtain ⟨w,l,u,g⟩ := h b p
  have ne : w ≠ [] := by rintro rfl; simp at l; omega
  have r := full ne g
  exact ⟨w,l,u,r,r.covers ne le_rfl⟩

end
end ConjectureLab.Collatz.Route
