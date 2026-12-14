module

public import ConjectureLab.CollatzMinimumScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Frequency and logarithmic first-entry times

Unboundedly many good prefixes correspond to unboundedly many
good bit lengths. The eventual conditions correspond separately.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Minima

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

def Sometimes (L s : ℕ) := ∀ n : ℕ, ∃ k ≥ n, Hit L k (s*k)

def Ultimately (L s : ℕ) := ∀ᶠ k : ℕ in atTop, Hit L k (s*k)

theorem Ultimately.sometimes (h : Ultimately L s) : Sometimes L s := by
  intro n
  exact ((eventually_ge_atTop n).and h).exists

theorem Sometimes.basin (h : Sometimes L s) : Basin L := by
  intro x p
  obtain ⟨k,l,a⟩ := h x
  obtain ⟨t,_,g⟩ := a x (l.trans_lt Nat.lt_two_pow_self) p
  exact ⟨t,g⟩

theorem bursts_iff : Bursts ↔ ∃ L s, Sometimes L s := by
  constructor
  · rintro ⟨c,p,q⟩
    obtain ⟨s,ps,f⟩ := entry_scale p
    refine ⟨s,4*s+1,fun n => ?_⟩
    obtain ⟨D,l,g⟩ := q (max s (n*s))
    obtain ⟨a,b⟩ := width_bound ps ((le_max_left _ _).trans l)
    exact ⟨D/s,(Nat.le_div_iff_mul_le ps).mpr ((le_max_right _ _).trans l),f a b g⟩
  rintro ⟨L,s,h⟩
  obtain ⟨B,p,g⟩ := h.basin.uniform
  obtain ⟨c,t,f⟩ := growth_scale p g s
  refine ⟨c,t,fun n => ?_⟩
  obtain ⟨k,l,w⟩ := h n
  exact ⟨(s+1)*k,l.trans (Nat.le_mul_of_pos_left k (Nat.succ_pos s)),
    f le_rfl (by rw [mul_assoc]; omega) w⟩

theorem logarithmic_iff : Exponential ↔ ∃ L s, Ultimately L s := by
  constructor
  · rintro ⟨c,p,q⟩
    obtain ⟨s,ps,f⟩ := entry_scale p
    obtain ⟨n,w⟩ := eventually_atTop.mp q
    refine ⟨s,4*s+1,(eventually_ge_atTop n).mono ?_⟩
    intro k l
    exact f le_rfl (by rw [mul_assoc]; omega) (w _ (l.trans (Nat.le_mul_of_pos_left k ps)))
  rintro ⟨L,s,h⟩
  obtain ⟨B,p,g⟩ := h.sometimes.basin.uniform
  obtain ⟨c,t,f⟩ := growth_scale p g s
  obtain ⟨n,u⟩ := eventually_atTop.mp h
  refine ⟨c,t,(eventually_ge_atTop (max (s+1) (n*(s+1)))).mono ?_⟩
  intro D l
  obtain ⟨a,b⟩ := width_bound (Nat.succ_pos s) ((le_max_left _ _).trans l)
  exact f a b (u _ ((Nat.le_div_iff_mul_le (Nat.succ_pos s)).mpr ((le_max_right _ _).trans l)))

theorem fixed_deadline : (∃ r y, Fixed r y) ↔ ∃ L s, Sometimes L s :=
  fixed_iff.trans bursts_iff

theorem uniform_deadline :
    (∃ r : ℕ, 0 < r ∧ ∀ᶠ D : ℕ in atTop, Many r 0 D) ↔ ∃ L s, Ultimately L s :=
  exponential_iff.symm.trans logarithmic_iff

theorem frequency_basin (h : Frequent r) : ∃ L, Basin L := by
  obtain ⟨L,_,e⟩ := bursts_iff.mp (frequent_prefix h)
  exact ⟨L,e.basin⟩

end
end Minima
end ConjectureLab.Collatz
