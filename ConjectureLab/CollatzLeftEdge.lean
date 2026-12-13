module

public import ConjectureLab.CollatzCutOrbits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Following the left endpoint of a boundary cell

Scale the left endpoint of a ternary boundary cell by one half.
At the first ternary precision where the quotient is in the region,
it belongs to the boundary. Only an odd input can require extra digits.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CutPairs
open Finset

noncomputable section

open Choices Cuts

variable {A : ℕ → Prop} {x y z w a b p q i j k H : ℕ}

def quotient (z b : ℕ) := 3^b*z/2

theorem quotient_zero (z : ℕ) : quotient z 0 = z/2 := by simp [quotient]

theorem quotient_next (z b : ℕ) : quotient z (b+1)/3 = quotient z b := by
  rw [quotient,quotient,Nat.div_div_eq_div_mul,mul_comm 2,← Nat.div_div_eq_div_mul,
    pow_succ',mul_assoc,Nat.mul_div_cancel_left _ (by decide)]

theorem quotient_more (z b k : ℕ) : quotient z (b+k)/3^k = quotient z b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc,pow_succ',← Nat.div_div_eq_div_mul,quotient_next,ih]

structure Lower (A : ℕ → Prop) (z b w : ℕ) : Prop where
  src : Leaf A z
  dst : Leaf A w
  value : quotient z b = w

theorem exists_lower (h : Region A) (f : Leaf A z) : ∃ b w, Lower A z b w := by
  classical
  obtain ⟨C,g⟩ := h.cofinite
  have e : ∃ b, A (quotient z b) := by
    refine ⟨2*C,g _ ?_⟩
    have lt : 2*C < 3^(2*C) :=
      Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _)
    have d := lt.trans_le (Nat.le_mul_of_pos_right _ (h.positive f.1))
    unfold quotient
    omega
  refine ⟨Nat.find e,_,f,⟨Nat.find_spec e,?_⟩,rfl⟩
  cases eq : Nat.find e with
  | zero =>
    rw [quotient_zero,Nat.div_div_eq_div_mul,mul_comm 2,← Nat.div_div_eq_div_mul]
    exact fun a => f.2 (h.binary a)
  | succ b =>
    rw [quotient_next]
    exact Nat.find_min e (by omega)

theorem Lower.exact (g : Lower A z b w) (h : Region A) :
    A (quotient z a) ↔ b ≤ a := by
  constructor
  · intro ok
    by_contra! l
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l.le
    apply g.dst.excludes h (show 0<d by omega)
    rwa [← g.value,quotient_more]
  · intro le
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    apply h.extend_three d
    rw [quotient_more,g.value]
    exact g.dst.1

theorem Lower.unique (g : Lower A z b w) (f : Lower A z a y) (h : Region A) :
    b=a ∧ w=y := by
  have eq := le_antisymm ((g.exact h).mp (by rw [f.value]; exact f.dst.1))
    ((f.exact h).mp (by rw [g.value]; exact g.dst.1))
  exact ⟨eq,by rw [← g.value,← f.value,eq]⟩

theorem Lower.zero (g : Lower A z b w) (h : Region A) :
    b=0 ↔ A (z/2) := by
  rw [← quotient_zero,g.exact h]
  omega

theorem Lower.forced (g : Lower A z b w) (h : Region A) (pos : 0<b) : z%2=1 :=
  (((h.next g.src.1).resolve_left (fun ok => pos.ne' ((g.zero h).mpr ok))).resolve_left g.src.2).1

theorem Lower.bounds (g : Lower A z b w) : 2*w ≤ 3^b*z ∧ 3^b*z < 2*(w+1) := by
  have e := g.value
  unfold quotient at e
  omega

theorem Lower.rounding (g : Lower A z b w) : 3^b*z = 2*w + z%2 := by
  have m : 3^b*z%2=z%2 := by rw [Nat.mul_mod,Nat.pow_mod]; simp
  have := g.bounds
  omega

end
end CutPairs
end ConjectureLab.Collatz
