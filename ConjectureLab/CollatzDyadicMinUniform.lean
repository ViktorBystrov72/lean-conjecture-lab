module

public import ConjectureLab.CollatzDyadicMinPairs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The continuation test is uniform within each progression
-/

@[expose] public section
namespace ConjectureLab.Collatz.DyadicMin

open Finset Filter Partners Frontier Savings Spectrum
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


theorem next_congr (a : 3*z+1 = 2^k*y) (b : 3*v+1 = 2^k*w)
    (e : z ≡ v [MOD 3^d]) : y ≡ w [MOD 3^(d+1)] := by
  apply Nat.ModEq.cancel_left_of_coprime (Routing.pow32 (d+1) k)
  rw [← a,← b,pow_succ']
  exact (e.mul_left' 3).add_right 1

theorem extend_le (h : 0 < d) (a : Optimal d t x z) (b : Optimal d s u v)
    (p : 3*z+1 = 2^k*y) (q : 3*v+1 = 2^k*w)
    (e : y ≡ w [MOD 3^(d+1)]) (l : y ≤ w) :
    Optimal (d+1) (t+k) x y ↔ Optimal (d+1) (s+k) u w := by
  obtain ⟨i,f⟩ := (Nat.modEq_iff_dvd' l).mp e
  have g : w = 3^(d+1)*i+y := by omega
  have r : v = 3^d*(2^k*i)+z := by
    rw [g,pow_succ'] at q
    linarith only [p,q]
  have pt : 0 < t := h.trans_le (a.path.2.symm.trans_le (oddSteps_le _ _))
  rw [r] at b
  obtain ⟨rfl,rfl⟩ := b.unique ((transfer pt).mpr a)
  rw [g,← mul_assoc,← pow_add]
  exact (transfer (by omega)).symm

theorem extend_iff (h : 0 < d) (a : Optimal d t x z) (b : Optimal d s u v)
    (p : 3*z+1 = 2^k*y) (q : 3*v+1 = 2^k*w) (e : z ≡ v [MOD 3^d]) :
    Optimal (d+1) (t+k) x y ↔ Optimal (d+1) (s+k) u w := by
  have f := next_congr p q e
  rcases le_total y w with l|l
  · exact extend_le h a b p q f l
  exact (extend_le h b a q p f.symm l).symm

theorem next_test (h : 0 < d) (o : ¬2 ∣ x) (r : Read d x t z)
    (p : 0 < k) (e : 3*z+1 = 2^k*y) (b : ¬2 ∣ y) :
    ¬Drop (d+1) x ↔ ¬Drop d x ∧ Allowed d (z % 3^d) k := by
  rw [← optimal_iff o (read_next r e b),← optimal_iff o r]
  constructor
  · intro a
    exact ⟨earlier a r p e,_,_,_,_,⟨p,r,e,a⟩,rfl⟩
  rintro ⟨a,s,u,v,w,g,f⟩
  exact (extend_iff h g.prefixOpt a g.step e f).mp g.opt

end
end ConjectureLab.Collatz.DyadicMin
