module

public import ConjectureLab.CollatzIncrementInterval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The largest inverse correction as a periodic function of the target
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open SlopeLaw InverseMass

/-- Only used on targets prime to three. -/
def time (d z : ℕ) := clock d (z%3^d)

def correction (d z : ℕ) : ℝ :=
  if d=0 then 0 else
    score d (time d z) (seed d (z%3^d)) (anchor d (z%3^d))

theorem correction_mod (d z : ℕ) : correction d (z%3^d) = correction d z := by
  simp only [correction,time,Nat.mod_mod]

theorem correction_eq (a : Optimal d t x z) : correction d z = score d t x z := by
  rcases Nat.eq_zero_or_pos d with rfl|l
  · have e : x = 2^t*z := image_of_path a.path
    rw [correction,ite_eq_left rfl,score,e]
    push_cast
    field_simp
    ring
  have u := unit_residue (z:=z) l (by
    rw [← a.path.1]
    exact unit_target (by rw [a.path.2]; exact l))
  have m := code l u
  have p := m.reduce l
  rw [anchor_mod (Nat.mod_lt _ (by positivity))] at p
  obtain ⟨e,f⟩ := p.unique (a.reduce l)
  have v := score_mod m
  rw [anchor_mod (Nat.mod_lt _ (by positivity))] at v
  rw [correction,ite_eq_right l.ne',time,v,f,e,score_mod a]

theorem opt_at (l : 0 < d) (u : ¬3 ∣ z) : ∃ x, Optimal d (time d z) x z := by
  have c := (code l (unit_residue l u)).reduce l
  rw [anchor_mod (Nat.mod_lt _ (by positivity))] at c
  have a := l.trans_le (code_bounds l (unit_residue l u)).1
  have m := (transfer (i:=z/3^d) a).mpr c
  rw [Nat.div_add_mod] at m
  exact ⟨_,m⟩

theorem correction_bounds (l : 0 < d) (u : ¬3 ∣ z) :
    0 ≤ correction d z ∧ correction d z < z := by
  obtain ⟨x,a⟩ := opt_at l u
  have p : 0 < x := by have := a.odd; omega
  have h := gain_bound a.path
  rw [gain,div_mul_eq_mul_div] at h
  rw [correction_eq a,score]
  exact ⟨sub_nonneg.mpr h,sub_lt_self _ (by positivity)⟩

theorem largest (l : 0 < d) (a : Path t d x z) : score d t x z ≤ correction d z := by
  obtain ⟨y,b⟩ := opt_at l (z:=z) (by
    rw [← a.1]; exact unit_target (by rw [a.2]; exact l))
  rw [correction_eq b,score_order]
  exact b.least a

end
end ConjectureLab.Collatz.Increments
