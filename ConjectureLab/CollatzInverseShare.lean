module

public import ConjectureLab.CollatzInverseMassTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A primitive class bounds one term of the mass

At an odd endpoint the bound becomes equality once the restored
images agree. This will let us follow each fixed offset relative
to the current odd count without a uniform bound on meeting times.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace InverseMass
open Finset

noncomputable section

open Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

def share (y d : ℕ) : ℝ := best y d * survival y

theorem share_nonneg (y d : ℕ) : 0 ≤ share y d :=
  mul_nonneg (best_pos _ _).le (survival_bounds y).1

theorem share_path (h : Path (cost d y) d z y) : share y d = survival z :=
  gain_balance h

theorem synced_price (p : Primitive x) (unit : ¬3 ∣ y)
    (a : Same (2^k*orbit grow d x) (2^t*y)) :
    t ≤ k+cost d y ∧ share y d ≤ survival x := by
  obtain ⟨z,h⟩ := cost_spec d unit
  have c : Same (2^(cost d y+k)*x) (2^t*z) := by
    apply (same_iterate d _ _).mp
    rw [grow_scale,grow_scale,Frontier.image_of_path h,pow_add,mul_assoc,mul_left_comm (2^t)]
    exact a.scale _
  have b : Rank (2^t*z) (cost d y+k) := p.rank c.symm
  have le := b.bound (saves_iff.mpr ⟨z,Same.refl _⟩)
  refine ⟨by omega,?_⟩
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le le
  rw [e,pow_add,mul_assoc,same_scale] at c
  rw [share_path h,← c.weight (Nat.mul_pos (Nat.two_pow_pos _) p.pos)]
  conv_rhs => rw [← scale_weight r x]
  exact le_mul_of_one_le_left (survival_bounds _).1 (one_le_pow₀ (by norm_num))

theorem exact_price (p : Primitive x) (unit : ¬3 ∣ y) (odd : ¬2 ∣ y)
    (a : 2^k*orbit grow d x = 2^t*y) :
    t = k+cost d y ∧ share y d = survival x := by
  have le := (synced_price p unit (d := d) (k := k) (t := t)
    (by rw [a]; exact Same.refl _)).1
  have b : k ≤ t := by
    by_contra! high
    have dv := (Nat.pow_dvd_pow 2 high).trans (show 2^k ∣ 2^t*y from ⟨_,a.symm⟩)
    rw [pow_succ] at dv
    exact odd ((Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos _)).mp dv)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le b
  rw [pow_add,mul_assoc] at a
  have q := Frontier.path_to_odd p.pos (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) a) odd
  have e : j = cost d y := by have := cost_le q; omega
  subst j
  exact ⟨rfl,share_path q⟩

theorem persistent (h : Same x z) :
    ∃ D, ∀ d ≥ D, orbit grow d x = orbit grow d z := by
  obtain ⟨D,e⟩ := h
  refine ⟨D,fun d l => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [grow_add,grow_add D j z,e]

end
end InverseMass
end ConjectureLab.Collatz
