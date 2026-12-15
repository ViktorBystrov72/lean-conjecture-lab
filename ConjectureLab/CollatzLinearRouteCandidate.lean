module

public import ConjectureLab.CollatzLinearRouteTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A short carry word distinguishes the length and width of a long zero run
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearRoute

open Finset Route Real
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t l d r : ℕ} {a : Bool} {w v u : List Bool}
variable {e f : List ℤ} {z : ℝ}
/-- The lower endpoint is x at level n. After the zero run the path
has a further v.length edges with carries e, in top to bottom order. -/
def Candidate (n x h : ℕ) (v : List Bool) (e : List ℤ) (j t : ℕ) : Prop :=
  t ≤ 2^(h+8) ∧ ∃ m y, v.length ≤ m ∧ digits m y v = e ∧
    visible h (bottom m y v) ∧ 27^j*bottom m y v = 2^t*location n x

theorem Candidate.exact (g : x ∈ active b n) (lh : 4 ≤ h) (l : v.length = h)
    (a : Candidate n x h v e i p) (c : Candidate n x h v e j t) : i=j ∧ p=t := by
  obtain ⟨u,m,y,r,f,q,s⟩ := a
  obtain ⟨d,k,z,b',a',p',t'⟩ := c
  have w := tight b' r (a'.trans f.symm)
  rw [l] at w
  have nz : location n x ≠ 0 := div_ne_zero (by exact_mod_cast rep_ne g) (by positivity)
  exact same_scale q p' lh w nz s t' u d

theorem Candidate.make (l : v.length = h) (k : u.length = j) (p : j < 2^h)
    (f : digits (n+j+h) y (v++u) = e ++ List.replicate j 0) (a : e.length = h)
    (c : ancestor (n+j+h) y (v++u) = x) (q : visible h (bottom (n+j+h) y v)) :
    Candidate n x h v e j (width u) := by
  have t : width u ≤ 2^(h+8) := by
    have := (width_bounds u).2
    rw [pow_add]
    omega
  rw [digits_append,l,add_tsub_cancel_right] at f
  rw [ancestor_append,l,add_tsub_cancel_right] at c
  obtain ⟨g,f⟩ := List.append_inj f (by rw [digits_length,l,a])
  have s := scaled (by omega : u.length ≤ n+j)
    (f.trans (congrArg (fun i => List.replicate i (0:ℤ)) k.symm))
  rw [bottom,k,add_tsub_cancel_right,c] at s
  refine ⟨t,n+j+h,y,by omega,g,q,?_⟩
  rw [bottom,l,add_tsub_cancel_right]
  exact s

end
end ConjectureLab.Collatz.LinearRoute
