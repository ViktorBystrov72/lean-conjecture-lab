module

public import ConjectureLab.CollatzSyncLive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A bounded difference at zero gap has a uniform chance of fusion
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

def atRisk (t x : ℕ) := mark (¬Meet t x (x+1))

def near (m : ℕ) (P : Node) :=
  mark (P.gap = 0 ∧ P.x ≠ P.y ∧ P.x ≤ P.y+m ∧ P.y ≤ P.x+m)

def edge : Node := ⟨0,0,0,1⟩

theorem equal_risk (t a x y z : ℕ) :
    risk t (a,x) (a,y) z = mark (¬Meet t (3^a*z+x) (3^a*z+y)) := by
  simp [risk,branch,label,Meet,and_comm]

theorem edge_risk (t : ℕ) : avg t (atRisk t) = walk t edge live := by
  rw [walk_live]
  congr 1
  funext z
  simpa [edge,Node.left,Node.right,atRisk] using (equal_risk t 0 0 1 z).symm

theorem meet_mod (t x y z : ℕ) :
    Meet t (z+x) (z+y) ↔ Meet t (z%2^t+x) (z%2^t+y) := by
  have e (a : ℕ) : z+a = 2^t*(z/2^t)+(z%2^t+a) := by
    rw [← add_assoc,Nat.div_add_mod]
  rw [e x,e y,Fusion.lift_meet]

theorem miss_bound (t : ℕ) (f : ℕ → ℝ) (l : ∀ i, f i ≤ 1)
    (b : z < 2^t) (e : f z = 0) : 1 ≤ 2^t*(1-avg t f) := by
  have g : 1 ≤ ∑ i ∈ range (2^t), (1-f i) := by
    calc 1 = 1 - f z := by rw [e,sub_zero]
         _ ≤ _ := by
           exact single_le_sum (f := fun i => 1-f i) (fun i _ => sub_nonneg.mpr (l i))
             (mem_range.mpr b)
  simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at g
  simp only [avg]
  rw [mul_sub,mul_div_cancel₀ _ (by positivity)]
  exact g

theorem rescue (f : Fusion.Fuse a a x y t) :
    1 ≤ 2^t*(1-avg t (risk t (a,x) (a,y))) := by
  obtain ⟨z,s,l,h,k⟩ := f
  have g : Meet s (3^a*z+x) (3^a*z+y) := ⟨h,Nat.add_left_cancel k⟩
  have v := g.advance (t-s)
  rw [Nat.add_sub_of_le l] at v
  have e (i : ℕ) : 3^a*z+i=2^t*(3^a*(z/2^t))+(3^a*(z%2^t)+i) := by
    calc _ = 3^a*(2^t*(z/2^t)+z%2^t)+i := by rw [Nat.div_add_mod]
         _ = _ := by ring
  rw [e x,e y,Fusion.lift_meet] at v
  apply miss_bound t (risk t (a,x) (a,y)) (fun _ => mark_le _) (Nat.mod_lt z (Nat.two_pow_pos t))
  rw [equal_risk,no (not_not.mpr v)]

end
end ConjectureLab.Collatz.Synchronization
