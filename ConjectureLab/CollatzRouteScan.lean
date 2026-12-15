module

public import ConjectureLab.CollatzRouteFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite search for aligned intervals without a descent
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Partners Positions Fusion

variable {d r s z u X L D B T : ℕ}

/-- All inputs in the block, including the left endpoint.
The deadline is measured in ordinary steps. -/
def scan (n B z x : ℕ) : Bool :=
  (List.range (2^n)).all fun i =>
    (List.range (B+1)).all fun j => decide (z ≤ orbit step j (x+i))

theorem scan_iff : scan n B z x ↔
    ∀ i < 2^n, ∀ j ≤ B, z ≤ orbit step j (x+i) := by
  simp only [scan,List.all_eq_true,List.mem_range,decide_eq_true_eq,Nat.lt_succ_iff]

def remaining (n d t B z r : ℕ) : Finset ℕ :=
  (Icc 1 (2^t*z/3^d)).filter fun x =>
    x%2^n = r ∧ 2^t*z < 3^d*x+2^precision d ∧
      3^d*(x+(2^n-1)) ≤ 2^t*z ∧ scan n B z x

theorem remaining_lower (f : Floor z z) (p : 1 < z) (g : Windows n d t z r) :
    2^(d/165) ≤ (remaining n d t B z r).card := by
  obtain ⟨S,c,_,a⟩ := g
  refine c.trans (card_le_card fun x hx => ?_)
  obtain ⟨l,w⟩ := a x hx
  have h := Nat.two_pow_pos n
  have q := w 0 h
  have u : ∀ i < 2^n, Floor z (x+i) :=
    fun i hi => f.extend (w i hi).2.2.1 (w i hi).2.2.2
  have v : z ≤ x+0 := u 0 h 0
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,(Nat.le_div_iff_mul_le (by positivity)).mpr
    (by rw [mul_comm]; simpa only [Nat.add_zero] using q.1.1)⟩,l,
    by simpa only [Nat.add_zero] using q.1.2,(w _ (by omega : 2^n-1 < 2^n)).1.1,
    scan_iff.mpr fun i hi j _ => u i hi j⟩

theorem remaining_empty (p : 1 < z) (u : ∀ x : ℕ, 0 < x → x ≤ 2^t*z →
    ∃ j ≤ B, orbit step j x = 1) : remaining n d t B z r = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x a
  obtain ⟨l,_,_,_,b⟩ := mem_filter.mp a
  obtain ⟨v,w⟩ := mem_Icc.mp l
  obtain ⟨j,g,e⟩ := u x v (w.trans (Nat.div_le_self _ _))
  have := scan_iff.mp b 0 (Nat.two_pow_pos _) j g
  rw [add_zero,e] at this
  omega

end
end ConjectureLab.Collatz.Route
