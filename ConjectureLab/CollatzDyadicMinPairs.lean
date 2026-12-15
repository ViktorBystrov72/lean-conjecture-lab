module

public import ConjectureLab.CollatzDyadicMinGap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Allowable gaps form consecutive pairs
-/

@[expose] public section
namespace ConjectureLab.Collatz.DyadicMin

open Finset Filter Partners Frontier Savings Spectrum
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


theorem Allowed.next (a : Allowed d v k) (o : ¬2 ∣ k) : Allowed d v (k+1) := by
  obtain ⟨t,x,z,y,g,e,r⟩ := a.parity True
  obtain ⟨w,rfl⟩ := r.mpr trivial
  have f : 3*z+1 = 2^(k+1)*w := by rw [g.step,pow_succ,mul_assoc]
  have c : 2^(k+1) ≡ 1 [MOD 3] := by
    rw [show k+1 = 2*((k+1)/2) by omega,pow_mul]
    simpa only [one_pow] using (show 2^2 ≡ 1 [MOD 3] by decide).pow ((k+1)/2)
  have b := c.mul_right w
  rw [← f,one_mul] at b
  change (3*z+1)%3 = w%3 at b
  have z' := end_even g.opt (by omega)
  rw [add_assoc] at z'
  exact ⟨_,_,_,_,⟨by omega,g.prefixRead,f,z'⟩,e⟩

theorem Allowed.exact (a : Allowed d v k) :
    ∃ t x z y, Extension d t x z k y ∧ z % 3^d = v ∧ ¬2 ∣ y := by
  obtain ⟨t,x,z,y,b,c,u⟩ := a.parity False
  exact ⟨_,_,_,_,b,c,u.mp⟩

theorem Allowed.length (a : Allowed d v k) : 0 < k ∧ k ≤ 3*d+4 := by
  obtain ⟨t,x,z,y,b,_,o⟩ := a.exact
  have := (b.opt.time o).2
  have := (b.prefixOpt.time b.prefixRead.2).1
  exact ⟨b.pos,by omega⟩

def gaps (d v : ℕ) := (range (3*d+5)).filter fun k => Allowed d v k

theorem mem_gaps : k ∈ gaps d v ↔ Allowed d v k := by
  rw [gaps,mem_filter,mem_range]
  exact ⟨And.right,fun a => ⟨Nat.lt_succ_of_le a.length.2,a⟩⟩

theorem consecutive (d v : ℕ) :
    ∃ j, 2*j ≤ 3*d+4 ∧ ∀ k, Allowed d v k ↔ 1 ≤ k ∧ k ≤ 2*j := by
  by_cases h : (gaps d v).Nonempty
  · let m := (gaps d v).max' h
    have a : Allowed d v m := mem_gaps.mp (max'_mem _ h)
    have b : 2 ∣ m := by
      by_contra o
      have l : m+1 ≤ m := le_max' _ _ (mem_gaps.mpr (a.next o))
      omega
    obtain ⟨j,e⟩ := b
    refine ⟨j,e ▸ a.length.2,fun k => ?_⟩
    rw [← e]
    exact ⟨fun u => ⟨u.length.1,le_max' _ _ (mem_gaps.mpr u)⟩,
      fun u => a.down u.1 u.2⟩
  refine ⟨0,by omega,fun k => ⟨fun u => (h ⟨_,mem_gaps.mpr u⟩).elim,?_⟩⟩
  omega

end
end ConjectureLab.Collatz.DyadicMin
