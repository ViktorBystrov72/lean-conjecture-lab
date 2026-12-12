module

public import ConjectureLab.CollatzCorePaths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Binary and ternary valuations of starting points

The core of a positive integer is what remains on removing powers
of two, then undoing lifts r ↦ 4r+1 as long as the predecessor is odd.
Both operations preserve boundedness of the entire reachable set.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Choices

def liftOdd : ℕ → ℕ → ℕ
  | 0, r => r
  | b+1, r => 4 * liftOdd b r + 1

def family (a b r : ℕ) := 2^a * liftOdd b r

theorem liftOdd_formula (b r : ℕ) : 3*liftOdd b r + 1 = 4^b * (3*r + 1) := by
  induction b with
  | zero => simp [liftOdd]
  | succ b ih => rw [liftOdd, pow_succ', Nat.mul_assoc, ← ih]; ring

theorem liftOdd_odd {r : ℕ} (h : r % 2 = 1) (b : ℕ) : liftOdd b r % 2 = 1 := by
  cases b with
  | zero => exact h
  | succ b => rw [liftOdd]; omega

theorem liftOdd_notCore {r : ℕ} (h : r % 2 = 1) (b : ℕ) : ¬ Core (liftOdd (b+1) r) := by
  have := liftOdd_odd h b
  rw [liftOdd]
  unfold Core
  omega

theorem family_exists {n : ℕ} (pos : 0 < n) : ∃ a b r, Core r ∧ n = family a b r := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases even : n % 2 = 0
    · obtain ⟨a, b, r, h, e⟩ := ih (n/2) (by omega) (by omega)
      refine ⟨a+1, b, r, h, ?_⟩
      rw [family, pow_succ', Nat.mul_assoc, ← family, ← e]
      omega
    by_cases h : n % 8 = 5
    · obtain ⟨a, b, r, hr, e⟩ := ih (n/4) (by omega) (by omega)
      cases a with
      | zero =>
        simp only [family, pow_zero, one_mul] at e
        exact ⟨0, b+1, r, hr, by simp only [family, pow_zero, one_mul, liftOdd, ← e]; omega⟩
      | succ a =>
        rw [family, pow_succ', Nat.mul_assoc] at e
        omega
    exact ⟨0, 0, n, ⟨by omega, h⟩, by simp [family, liftOdd]⟩

theorem liftOdd_unique {r s : ℕ} (hr : Core r) (hs : Core s) {b d : ℕ}
    (h : liftOdd b r = liftOdd d s) : b = d ∧ r = s := by
  induction b generalizing d with
  | zero =>
    cases d with
    | zero => exact ⟨rfl, h⟩
    | succ d => exact (liftOdd_notCore hs.1 d (h ▸ show Core (liftOdd 0 r) from hr)).elim
  | succ b ih =>
    cases d with
    | zero => exact (liftOdd_notCore hr.1 b (h.symm ▸ show Core (liftOdd 0 s) from hs)).elim
    | succ d =>
      rw [liftOdd, liftOdd] at h
      obtain ⟨rfl, rfl⟩ := ih (show liftOdd b r = liftOdd d s by omega)
      exact ⟨rfl, rfl⟩

theorem family_unique {r s : ℕ} (hr : Core r) (hs : Core s) {a b c d : ℕ}
    (h : family a b r = family c d s) : a = c ∧ b = d ∧ r = s := by
  unfold family at h
  induction a generalizing c with
  | zero =>
    cases c with
    | zero =>
      simp only [pow_zero, one_mul] at h
      exact ⟨rfl, liftOdd_unique hr hs h⟩
    | succ c =>
      have := liftOdd_odd hr.1 b
      rw [pow_zero, one_mul, pow_succ', Nat.mul_assoc] at h
      omega
  | succ a ih =>
    cases c with
    | zero =>
      have := liftOdd_odd hs.1 d
      rw [pow_zero, one_mul, pow_succ', Nat.mul_assoc] at h
      omega
    | succ c =>
      rw [pow_succ', pow_succ', Nat.mul_assoc, Nat.mul_assoc 2 (2^c)] at h
      obtain ⟨rfl, hh⟩ := ih (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h)
      exact ⟨rfl, hh⟩

/-- The set reachable by arbitrary legal choices from x is bounded. -/
def Safe (x : ℕ) : Prop := ∃ B : ℕ, ∀ y, Visits x y → y ≤ B

def ForceBounded : Prop := ∀ x : ℕ, Safe x

theorem Safe.descend {x y : ℕ} (h : Safe x) (v : Visits x y) : Safe y := by
  obtain ⟨B, bound⟩ := h
  exact ⟨B, fun z hz => bound z (v.trans hz)⟩

theorem step_visits {x y : ℕ} (h : Allowed x y) : Visits x y := ⟨1, y, h, rfl⟩

theorem safe_iff (x : ℕ) : Safe x ↔ Safe (x/2) ∧ (x % 2 = 1 → Safe ((3*x+1)/2)) := by
  constructor
  · intro h
    exact ⟨h.descend (step_visits (.inl rfl)), fun hx =>
      h.descend (step_visits (.inr ⟨hx, rfl⟩))⟩
  rintro ⟨⟨B, bound⟩, ext⟩
  have up : ∃ C, x % 2 = 1 → ∀ y, Visits ((3*x+1)/2) y → y ≤ C := by
    by_cases odd : x%2 = 1
    · obtain ⟨C, hc⟩ := ext odd
      exact ⟨C, fun _ => hc⟩
    exact ⟨0, fun h => (odd h).elim⟩
  obtain ⟨C, hc⟩ := up
  refine ⟨max x (max B C), fun y hy => ?_⟩
  obtain ⟨t, path⟩ := hy
  cases t with
  | zero => rw [Walk] at path; omega
  | succ t =>
    obtain ⟨z, hz, tail⟩ := path
    rcases hz with rfl | ⟨odd, rfl⟩
    · have := bound y ⟨_, tail⟩; omega
    · have := hc odd y ⟨_, tail⟩; omega

theorem safe_double (x : ℕ) : Safe (2*x) ↔ Safe x := by
  rw [safe_iff]
  simp

theorem safe_odd (x : ℕ) : Safe (2*x+1) ↔ Safe x ∧ Safe (3*x+2) := by
  rw [safe_iff, show (2*x+1)/2 = x by omega, show (2*x+1)%2 = 1 by omega,
    show (3*(2*x+1)+1)/2 = 3*x+2 by omega]
  simp

theorem safe_lift {x : ℕ} (odd : x % 2 = 1) : Safe (4*x+1) ↔ Safe x := by
  have e : 3*x+1 = 2*((3*x+1)/2) := by omega
  rw [show 4*x+1 = 2*(2*x)+1 by ring, safe_odd, safe_double,
    show 3*(2*x)+2 = 2*(3*x+1) by ring, safe_double, e, safe_double]
  exact ⟨And.left, fun hx => ⟨hx, ((safe_iff x).mp hx).2 odd⟩⟩

theorem safe_family {r : ℕ} (odd : r%2 = 1) (a b : ℕ) :
    Safe (family a b r) ↔ Safe r := by
  unfold family
  induction a with
  | zero =>
    rw [pow_zero, one_mul]
    induction b with
    | zero => rfl
    | succ b ih => rw [liftOdd, safe_lift (liftOdd_odd odd _), ih]
  | succ a ih => rw [pow_succ', Nat.mul_assoc, safe_double, ih]


theorem family_visits (a b r : ℕ) : Visits (family a b r) r := by
  unfold family
  have e : Visits (2^a * liftOdd b r) (liftOdd b r) := by
    have h := (Visits.refl (2^a * liftOdd b r)).halves a
    rwa [Nat.mul_div_cancel_left _ (by positivity)] at h
  refine e.trans ?_
  clear e
  induction b with
  | zero => exact Visits.refl _
  | succ b ih =>
    refine Visits.trans ?_ ih
    have h := (Visits.refl (liftOdd (b+1) r)).half.half
    rwa [liftOdd, show (4*liftOdd b r+1)/2/2 = liftOdd b r by omega] at h

theorem unsafe_iff (x : ℕ) : ¬ Safe x ↔ ∀ y, Visits x y := by
  rw [← visits_unbounded_iff]
  unfold Safe
  push Not
  constructor
  · intro h B
    obtain ⟨y, v, hi⟩ := h B
    exact ⟨y, hi.le, v⟩
  · intro h B
    obtain ⟨y, hi, v⟩ := h (B+1)
    exact ⟨y, v, hi⟩

theorem Safe.repeats {x : ℕ} (h : Safe x) : ¬ InjectiveOrbit x := by
  intro esc
  exact (unsafe_iff x).mpr (fun m => ((injective_iff_heads x).mp esc m).visits) h

theorem ForceBounded.noEscape (h : ForceBounded) : NoEscape := fun x _ => (h x).repeats

/-- One unbounded reachable set would force every sufficiently large
core to reach all natural numbers. -/
theorem eventual_universal (h : ¬ ForceBounded) :
    ∃ N, ∀ r ≥ N, Core r → ∀ m, Visits r m := by
  obtain ⟨x, bad⟩ := not_forall.mp h
  obtain ⟨N, hN⟩ := eventually_visits x
  exact ⟨N, fun r hi hr m => (hN r hi hr).trans ((unsafe_iff x).mp bad m)⟩

theorem forceBounded_iff_cofinal :
    ForceBounded ↔ ∀ N : ℕ, ∃ r ≥ N, Core r ∧ Safe r := by
  constructor
  · exact fun h N => ⟨8*N+1, by omega, by unfold Core; omega, h _⟩
  intro cof x
  obtain ⟨N, visit⟩ := eventually_visits x
  obtain ⟨r, large, hr, h⟩ := cof N
  exact h.descend (visit r large hr)

/-- In the unbounded case, the positive starts with bounded reachable
sets are a disjoint union of finitely many two-parameter families. -/
theorem finite_families (h : ¬ ForceBounded) :
    ∃ S : Finset ℕ, (∀ r ∈ S, Core r) ∧
    ∀ n : ℕ, 0 < n → (Safe n ↔ ∃ r ∈ S, ∃ a b, n = family a b r) := by
  classical
  obtain ⟨N, all⟩ := eventual_universal h
  refine ⟨(Finset.range N).filter (fun r => Core r ∧ Safe r),
    fun r hr => (Finset.mem_filter.mp hr).2.1, fun n pos => ?_⟩
  constructor
  · intro hn
    obtain ⟨a, b, r, hr, rfl⟩ := family_exists pos
    have hs := (safe_family hr.1 a b).mp hn
    have small : r < N := by
      by_contra! hi
      exact (unsafe_iff r).mpr (all r hi hr) hs
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr small, hr, hs⟩, a, b, rfl⟩
  · rintro ⟨r, hS, a, b, rfl⟩
    obtain ⟨hr, hs⟩ := (Finset.mem_filter.mp hS).2
    exact (safe_family hr.1 a b).mpr hs

end Choices
end ConjectureLab.Collatz
