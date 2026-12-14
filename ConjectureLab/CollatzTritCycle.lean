module

public import ConjectureLab.CollatzTritDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite test for cycles from leading digits alone
-/

@[expose] public section
namespace ConjectureLab.Collatz.LeadTrit

open Filter Finset Delays Rounding

noncomputable section

variable {x y t d s i k m n : ℕ}

open Real Periods Joint Savings InverseMass ResidueBounds

/-- A high count in the first t digits. -/
def excess (x t : ℕ) : Prop := 3^(2*t+3) ≤ 2^(2*t)*3^(2*count t x)

theorem excess_iff : excess x t ↔ 3*log 3 ≤ 2*drift t x := by
  have e : excess x t ↔ (3:ℝ)^(2*t+3) ≤ 2^(2*t)*3^(2*count t x) := by
    unfold excess
    norm_cast
  rw [e,← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,drift]
  push_cast
  constructor <;> intro h <;> linarith only [h]

theorem excess_error (p : 0 < x) (e : excess x t) : log 3 < 2*errorTerm t x := by
  linarith only [(drift_bounds p t).2,excess_iff.mp e]

theorem injective_iff (p : 0 < x) : InjectiveOrbit x ↔ ∀ t, ¬excess x t := by
  constructor
  · intro h t e
    have a : ∀ i < t, 1 < orbit shortcut i x :=
      fun i _ => lt_of_lt_of_le (by decide : 1 < 3145728) (misses p (escapes_miss p h))
    exact (excess_error p e).not_ge (simple_bound p a (Function.Injective.injOn h)).le
  intro a
  by_contra r
  obtain ⟨t,h⟩ := unbounded p r (3*log 3/2)
  exact a t (excess_iff.mpr (by linarith only [h]))

def certificate (x t : ℕ) : Prop := excess x t ∧ ∀ i ≤ t, ¬test (orbit shortcut i x)

theorem before_excess (p : 0 < x) (a : certificate x t) :
    ∀ i < t, 1 < orbit shortcut i x := by
  intro i hi
  have u := shortcut_positive p i
  by_contra! h
  have q : orbit shortcut i x = 1 := by omega
  apply a.2 (i+1) hi
  rw [shortcut_orbit_add,q]
  exact (test_iff (by decide : 0 < orbit shortcut 1 1)).mpr (.inl rfl)

theorem certificate_sound (p : 0 < x) (a : certificate x t) :
    ¬ReachesOne step x ∧ ¬InjectiveOrbit x := by
  have b := before_excess p a
  refine ⟨fun h => ?_,fun r => (injective_iff p).mp r t a.1⟩
  obtain ⟨s,d,c⟩ := exists_clock p h
  have u : t ≤ s := le_of_not_gt (fun l => (b s l).ne' c.path.1)
  exact (excess_error p a.1).not_ge
    (simple_bound p b (c.simple.mono (fun _ h => range_mono u h))).le

theorem certificate_repeat (p : 0 < x) (a : certificate x t) :
    ∃ i < t, ∃ j < t, i < j ∧ orbit shortcut i x = orbit shortcut j x := by
  by_contra! h
  apply (excess_error p a.1).not_ge
  apply (simple_bound p (before_excess p a) ?_).le
  intro i hi j hj e
  rcases lt_trichotomy i j with l|l|l
  · exact (h i (mem_range.mp hi) j (mem_range.mp hj) l e).elim
  · exact l
  exact (h j (mem_range.mp hj) i (mem_range.mp hi) l e.symm).elim

theorem certificate_iff (p : 0 < x) :
    (∃ t, certificate x t) ↔ ¬ReachesOne step x ∧ ¬InjectiveOrbit x := by
  refine ⟨fun ⟨_,a⟩ => certificate_sound p a,?_⟩
  rintro ⟨h,v⟩
  rw [injective_iff p] at v
  push Not at v
  obtain ⟨t,g⟩ := v
  exact ⟨t,g,fun i _ w => h ((reach_iff p).mpr ⟨i,(fill (shortcut_positive p i)).mp w⟩)⟩

end
end ConjectureLab.Collatz.LeadTrit
