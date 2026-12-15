module

public import ConjectureLab.CollatzSyncMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Independent high digits and permutation of finite residue classes
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

theorem avg_split (t s : ℕ) (f : ℕ → ℝ) :
    avg (t+s) f = avg t (fun r => avg s fun z => f (2^t*z+r)) := by
  have h : (∑ z ∈ range (2^(t+s)), f z) =
      ∑ r ∈ range (2^t), ∑ z ∈ range (2^s), f (2^t*z+r) := by
    rw [← sum_product (f := fun p : ℕ × ℕ => f (2^t*p.2+p.1))]
    have p := Nat.two_pow_pos t
    refine sum_bij' (fun z _ => (z%2^t,z/2^t)) (fun q _ => 2^t*q.2+q.1) ?_ ?_ ?_ ?_ ?_
    · intro z g
      refine mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ p),mem_range.mpr ?_⟩
      rwa [Nat.div_lt_iff_lt_mul p,← pow_add,add_comm,← mem_range]
    · rintro ⟨r,z⟩ g
      simp only [mem_product,mem_range] at g
      rw [mem_range,pow_add]
      exact (Nat.add_lt_add_left g.1 _).trans_le (by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ g.2)
    · exact fun z _ => Nat.div_add_mod _ _
    · rintro ⟨r,z⟩ g
      have l := mem_range.mp (mem_product.mp g).1
      simp [Nat.mod_eq_of_lt l,Nat.mul_add_div p,Nat.div_eq_of_lt l]
    · intro z _
      simp [Nat.div_add_mod]
  simp only [avg,h,← sum_div]
  rw [pow_add]
  ring

theorem avg_one (f : ℕ → ℝ) : avg 1 f = (f 0+f 1)/2 := by
  simp [avg,sum_range_succ]

def OnBits (t : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ ⦃x y⦄, x ≡ y [MOD 2^t] → f x = f y

theorem OnBits.twist {f : ℕ → ℝ} (h : OnBits t f) (a x : ℕ) :
    avg t (fun z => f (3^a*z+x)) = avg t f := by
  have p := Nat.two_pow_pos t
  simp only [avg]
  congr 1
  refine sum_bij (fun z _ => (3^a*z+x)%2^t) (fun _ _ => mem_range.mpr (Nat.mod_lt _ p))
    ?_ ?_ (fun _ _ => h (Nat.mod_modEq _ _).symm)
  · intro i l j b e
    have hh : 3^a*i+x ≡ 3^a*j+x [MOD 2^t] := e
    exact ((Nat.ModEq.add_right_cancel (Nat.ModEq.refl x) hh).cancel_left_of_coprime
      (Routing.pow32 _ _).symm).eq_of_lt_of_lt (mem_range.mp l) (mem_range.mp b)
  intro i g
  obtain ⟨z,e⟩ := Fusion.select a x t i
  refine ⟨z%2^t,mem_range.mpr (Nat.mod_lt _ p),?_⟩
  have b := (((Nat.mod_modEq z (2^t)).mul_left (3^a)).add_right x).trans e
  exact (show (3^a*(z%2^t)+x)%2^t=i%2^t from b).trans (Nat.mod_eq_of_lt (mem_range.mp g))

end
end ConjectureLab.Collatz.Synchronization
