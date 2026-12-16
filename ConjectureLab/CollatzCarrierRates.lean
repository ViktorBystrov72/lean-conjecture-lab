module

public import ConjectureLab.CollatzCarrierWindows
import Mathlib.Tactic.Linarith

/-!
# Changing the deadline in the sparse graph

An increase in the rate only deletes visits. The first hit for a longer
deadline factors through the first hit for every shorter deadline. The
statement includes starts already in one or both sets.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Carrier

open Real

variable {x j a b t : ℕ} {v w : Rate}

theorem Fits.mono (h : Fits x j v) (l : v.num * w.den ≤ w.num * v.den) :
    Fits x j w := by
  have m : (v.num : ℝ) * w.den ≤ w.num * (v.den : ℝ) := by exact_mod_cast l
  have p : (0 : ℝ) < v.num := by exact_mod_cast v.pos
  have q : (0 : ℝ) < w.num := by exact_mod_cast w.pos
  unfold Fits at h ⊢
  apply lt_of_mul_lt_mul_left _ p.le
  linarith only [mul_lt_mul_of_pos_left h q, mul_le_mul_of_nonneg_right m
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) j) log_two_pos.le)]

theorem Pass.mono (h : Pass x v) (l : v.num * w.den ≤ w.num * v.den) :
    Pass x w := by
  rcases h with e|⟨i,p,f⟩
  · exact Or.inl e
  exact Or.inr ⟨i,p,f.mono l⟩

theorem Member.anti (h : Member x w) (l : v.num * w.den ≤ w.num * v.den) :
    Member x v := ⟨h.1,fun e => h.2 (e.mono l)⟩

theorem Hit.mono (h : Hit x a v) (k : Hit x t w)
    (l : v.num * w.den ≤ w.num * v.den) : a ≤ t := by
  by_contra! f
  exact k.stop.2 ((h.earlier t f).mono l)

/-- Composition at the intermediate stopping point, with an exact date. -/
theorem Hit.chain (h : Hit x a v) (l : v.num * w.den ≤ w.num * v.den) :
    Hit x (a+b) w ↔ Hit (orbit shortcut a x) b w := by
  refine ⟨Hit.tail,fun k => ⟨h.pos,by rw [shortcut_orbit_add]; exact k.stop,?_⟩⟩
  intro i f
  rcases lt_or_ge i a with p|p
  · exact (h.earlier i p).mono l
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le p
  rw [shortcut_orbit_add]
  exact k.earlier r (by omega)

theorem Hit.factor (h : Hit x a v) (l : v.num * w.den ≤ w.num * v.den) :
    Hit x t w ↔ ∃ i, t = a+i ∧ Hit (orbit shortcut a x) i w := by
  constructor
  · intro k
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (h.mono k l)
    exact ⟨i,rfl,k.tail⟩
  rintro ⟨i,rfl,k⟩
  exact (h.chain l).mpr k

/-- Increasing the rate can only decrease the value at the first hit.
Equality is equivalent to equality of the two dates. -/
theorem Hit.value (h : Hit x a v) (k : Hit x t w)
    (l : v.num * w.den ≤ w.num * v.den) :
    orbit shortcut t x ≤ orbit shortcut a x ∧
    (orbit shortcut t x = orbit shortcut a x ↔ t = a) := by
  rcases (h.mono k l).eq_or_lt with e|f
  · subst t
    exact ⟨le_rfl,iff_of_true rfl rfl⟩
  exact ⟨(k.lt f).le,iff_of_false (k.lt f).ne f.ne'⟩

theorem three_members (h : Member x doubled) : Member x clipped ∧ Member x original := by
  exact ⟨h.anti (by decide),h.anti (by decide)⟩

theorem three_hits (h : Hit x a original) (k : Hit x b clipped) (m : Hit x t doubled) :
    a ≤ b ∧ b ≤ t ∧ Hit (orbit shortcut a x) (b-a) clipped ∧
      Hit (orbit shortcut b x) (t-b) doubled := by
  have p := h.mono k (by decide)
  have q := k.mono m (by decide)
  refine ⟨p,q,(h.chain (by decide)).mp ?_,(k.chain (by decide)).mp ?_⟩
  · rwa [Nat.add_sub_of_le p]
  rwa [Nat.add_sub_of_le q]

end ConjectureLab.Collatz.Carrier
