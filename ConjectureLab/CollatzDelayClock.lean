module

public import ConjectureLab.CollatzArrivalClasses
public import ConjectureLab.CollatzMinimumExamples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Identifying the first visit on both clocks

The first power of two in the restored sequence fixes the two
counts. At that depth the exponent is the number of shortcuts.
Adding the depth gives the ordinary first-visit time.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Delays

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Fusion Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

structure Clock (x t d : ℕ) : Prop where
  pos : 0 < x
  hit : orbit grow d x = 2^t
  earlier : ∀ j < d, ∀ s, orbit grow j x ≠ 2^s

theorem Clock.path (h : Clock x t d) : Path t d x 1 :=
  Frontier.path_to_odd h.pos (by rw [h.hit,mul_one]) (by decide)

theorem Clock.first (h : Clock x t d) : Fusion.First t d x 1 := by
  have f := h.path
  refine ⟨f,by rw [← f.2,Periods.expand,f.1],?_⟩
  rw [← f.2]
  apply expand_above
  intro i hi
  by_contra! l
  have v : orbit shortcut i x = 1 := Nat.le_antisymm l (shortcut_positive h.pos i)
  have e := one_image (show Path i (oddSteps i x) x 1 from ⟨v,rfl⟩)
  have a : oddSteps i x ≤ d := (oddSteps_mono hi.le x).trans_eq f.2
  rcases a.eq_or_lt with g|g
  · rw [g,h.hit] at e
    exact hi.ne (Nat.pow_right_injective (by decide : 2 ≤ 2) e.symm)
  exact h.earlier _ g i e

theorem Clock.unique (h : Clock x t d) (g : Clock x s j) : t = s ∧ d = j := by
  rcases lt_trichotomy d j with p|p|p
  · exact (g.earlier d p t h.hit).elim
  · subst j
    exact ⟨Nat.pow_right_injective (by decide : 2 ≤ 2) (h.hit.symm.trans g.hit),rfl⟩
  exact (h.earlier j p s g.hit).elim

theorem exists_clock (p : 0 < x) (h : ReachesOne step x) : ∃ t d, Clock x t d := by
  classical
  have e := (reaches_iff_grow p).mp h
  obtain ⟨t,b⟩ := Nat.find_spec e
  exact ⟨t,Nat.find e,p,b,fun i l s f => Nat.find_min e l ⟨s,f⟩⟩

theorem first_iff (p : 0 < x) :
    (orbit step D x = 1 ∧ AboveUntil D x 1) ↔ ∃ t d, Clock x t d ∧ D=t+d := by
  refine ⟨?_,fun ⟨t,d,h,e⟩ => e ▸ h.first.2⟩
  rintro ⟨h,b⟩
  obtain ⟨t,d,w⟩ := exists_clock p ⟨D,h⟩
  refine ⟨t,d,w,?_⟩
  rcases lt_trichotomy D (t+d) with a|a|a
  · exact (h.not_gt (w.first.2.2 _ a)).elim
  · exact a
  exact (w.first.2.1.not_gt (b _ a)).elim

theorem Clock.later (h : Clock x t d) (j : ℕ) :
    orbit grow (d+j) x = 2^(t+2*j) := by rw [grow_add,h.hit,grow_powers]

theorem Clock.member (h : Clock x t d) :
    orbit grow j x = 2^s ↔ d ≤ j ∧ s+2*d = t+2*j := by
  rcases lt_or_ge j d with a|a
  · exact iff_of_false (h.earlier _ a _) (fun b => a.not_ge b.1)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [h.later,(Nat.pow_right_injective (by decide : 2 ≤ 2)).eq_iff]
  omega

end
end Delays
end ConjectureLab.Collatz
