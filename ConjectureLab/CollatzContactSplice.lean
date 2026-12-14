module

public import ConjectureLab.CollatzMinimumExamples
public import ConjectureLab.CollatzPeakChains
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Comparing arrivals along a least restored image

When two paths meet, the same remaining odd inputs can be appended
to either one. The normalized minimum compares their slopes even
when their odd counts are different.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Contacts

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Minima Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

structure Source (D x : ℕ) : Prop where
  pos : 0 < x
  image : orbit grow D x = bottom D
  least : ∀ z, 0 < z → orbit grow D z = bottom D → x ≤ z

theorem source_exists (D : ℕ) : ∃ x, Source D x := by
  classical
  have e := attained D
  exact ⟨Nat.find e,(Nat.find_spec e).1,(Nat.find_spec e).2,
    fun z p h => Nat.find_min' e ⟨p,h⟩⟩

theorem Source.bound (h : Source D x) : (x:ℝ) ≤ normalized D := source_bound h.image

theorem after_path (p : Path t j x y) (r : ℕ) :
    gain t j * level (j+r) x = level r y := by
  unfold gain level
  rw [grow_add,Frontier.image_of_path p,grow_scale,pow_add]
  push_cast
  field_simp

theorem Source.suffix (h : Source (j+r) x) (p : Path t j x y) :
    gain t j * normalized (j+r) = level r y := by
  simpa only [level,h.image,normalized] using after_path p r

theorem Source.floor (h : Source (j+r) x) (p : Path t j x y) :
    normalized r ≤ gain t j * normalized (j+r) := by
  rw [h.suffix p]
  exact normalized_le ((shortcut_positive h.pos t).trans_eq p.1) r

theorem Source.interior (h : Source (j+r) x) (p : Path t j x y) :
    normalized j * normalized r ≤ y * normalized (j+r) := by
  have a := normalized_le h.pos j
  have u := after_path p 0
  rw [Nat.add_zero,show level 0 y = y by simp [level,orbit]] at u
  calc
    _ ≤ normalized j * (gain t j * normalized (j+r)) :=
      mul_le_mul_of_nonneg_left (h.floor p) (normalized_pos _).le
    _ = gain t j * normalized j * normalized (j+r) := by ring
    _ ≤ gain t j * level j x * normalized (j+r) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a (gain_pos _ _).le)
        (normalized_pos _).le
    _ = _ := by rw [u]

theorem Source.compare (h : Source (j+r) x) (p : Path t j x y) (q : Path s i z y) :
    gain s i * normalized (i+r) ≤ gain t j * normalized (j+r) := by
  have pz := Peaks.source_pos ((shortcut_positive h.pos t).trans_eq p.1) q.1
  rw [h.suffix p,← after_path q]
  exact mul_le_mul_of_nonneg_left (normalized_le pz _) (gain_pos _ _).le

theorem Source.shorter (h : Source (j+r) x) (p : Path t j x y)
    (q : Path s i z y) (a : gain t j < gain s i) : i < j := by
  by_contra! e
  have u := normalized_strict.monotone (Nat.add_le_add_right e r)
  exact (h.compare p q).not_gt
    (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos a u (gain_pos _ _).le (normalized_pos _))

theorem Source.tie (h : Source (j+r) x) (p : Path t j x y)
    (q : Path s i z y) (a : gain s i = gain t j) : x ≤ z := by
  obtain ⟨rfl,rfl⟩ := Midpoints.gain_eq a
  apply h.least z (Peaks.source_pos ((shortcut_positive h.pos _).trans_eq p.1) q.1)
  rw [← h.image,grow_add,grow_add,Frontier.image_of_path p,Frontier.image_of_path q]

end
end Contacts
end ConjectureLab.Collatz
