module

public import ConjectureLab.CollatzSpectrumCutoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The highest possible row is a one-step inverse image
-/

@[expose] public section
namespace ConjectureLab.Collatz.Spectrum

open Finset Filter Partners Frontier Savings
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


theorem stops_above (p : 0 < B) (h : stop a s B j) : 2*a ≤ s+2*j := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_mul]
  exact (Nat.le_mul_of_pos_right _ (by positivity : 0 < B*3^j)).trans h

theorem top_power (pn : 0 < n) (e : orbit grow a n = 2^s)
    (h : stop a s B (D+1)) (v : w ∈ row n B D) : Power (grow w) := by
  obtain ⟨lt,f,_⟩ := mem_row.mp v
  apply force (l := 1) pn e f
  unfold stop at h
  rw [show s+2*(D+1)=s+2*D+2 by omega,pow_add 2,pow_succ 3] at h
  have p : 0 < 2^(s+2*D) := by positivity
  rw [show (1:ℕ)+1=2 by rfl]
  linarith only [p,h,Nat.mul_lt_mul_of_pos_left lt (by positivity : 0 < 4^a)]

theorem top_iff (pn : 0 < n) (e : orbit grow a n = 2^s) (h : stop a s B (D+1)) :
    w ∈ row n B D ↔ w < B*3^D ∧ grow w = 2^(s+2*(D+1)-2*a) ∧ (0 < D → ¬3 ∣ w) := by
  by_cases p : 0 < B
  · have f := power_witness e (stops_above p h)
    constructor
    · intro v
      obtain ⟨lt,g,u⟩ := mem_row.mp v
      have q := g.iterate 1
      rw [← grow_add] at q
      exact ⟨lt,(top_power pn e h v).same ⟨_,rfl⟩ (q.symm.trans f),u⟩
    rintro ⟨b,z,u⟩
    refine mem_row.mpr ⟨b,(same_iterate 1 _ _).mp ?_,u⟩
    rw [← grow_add]
    change Same _ (grow w)
    rwa [z]
  simp [mem_row,show B=0 by omega]

end
end ConjectureLab.Collatz.Spectrum
