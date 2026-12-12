module

public import ConjectureLab.CollatzChoiceBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Almost-everywhere descent for every trajectory of the enlarged graph

The exceptional count below N is at most 672 N^(316/317). We express
the power bound without real powers. The exception includes a trajectory
that stays exactly at the floor, such as the ordinary cycle from 1.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Choices
open Finset

/-- No restriction on how the next edge is chosen. -/
def Follows (f : ℕ → ℕ) : Prop :=
  ∀ i, Allowed (f i) (f (i+1)) ∨ f (i+1) = f i / 3

def Resistant (n : ℕ) : Prop :=
  0 < n ∧ ∃ f, f 0 = n ∧ Follows f ∧ ∀ i, n ≤ f i

theorem Resistant.above {n : ℕ} (h : Resistant n) (k : ℕ) :
    ∃ y, Above n k n y := by
  obtain ⟨pos, f, first, rule, holds⟩ := h
  have advance (t i : ℕ) (path : Above n t n (f i)) :
      ∃ j, Above n (t+1) n (f j) := by
    generalize eq : f i = m at path
    induction m using Nat.strong_induction_on generalizing i with
    | ind m ih =>
      rcases rule i with step | drop
      · rw [eq] at step
        exact ⟨i+1, .binary path step (holds _)⟩
      · rw [eq] at drop
        have lt : f (i+1) < m := by have := holds (i+1); omega
        apply ih _ lt (i+1) rfl
        rw [drop]
        exact .ternary path (by rw [← drop]; exact holds _)
  have stages (t : ℕ) : ∃ i, Above n t n (f i) := by
    induction t with
    | zero => exact ⟨0, by rw [first]; exact .start _ le_rfl⟩
    | succ t ih =>
      obtain ⟨i, path⟩ := ih
      exact advance t i path
  obtain ⟨i, path⟩ := stages k
  exact ⟨_, path⟩

theorem Above.lower {B t n y b : ℕ} (h : Above B t n y) (le : b ≤ B) :
    Above b t n y := by
  induction h with
  | start _ hn => exact .start _ (le.trans hn)
  | binary _ step big ih => exact .binary ih step (le.trans big)
  | ternary _ big ih => exact .ternary ih (le.trans big)

theorem Resistant.cover {n k a : ℕ} (h : Resistant n)
    (lo : 3 ^ a ≤ n) (hi : n < 2 ^ k) : n ∈ Choices.cover k a := by
  obtain ⟨_, path⟩ := h.above k
  exact (path.lower lo).exception hi

theorem Resistant.of_usual {n : ℕ} (pos : 0 < n)
    (high : ∀ k, n ≤ orbit shortcut k n) : Resistant n := by
  refine ⟨pos, fun k => orbit shortcut k n, rfl, fun i => .inl ?_, high⟩
  dsimp only
  rw [shortcut_orbit_add i 1]
  exact shortcut_allowed _

set_option exponentiation.threshold 2048

def level (m : ℕ) := 200 * m / 317

theorem level_le (m : ℕ) : 3 ^ level m ≤ 2 ^ m := by
  have raw := Nat.pow_le_pow_left (show 3 ^ 200 ≤ 2 ^ 317 by decide +kernel) m
  apply le_of_not_gt
  intro lt
  have bad := Nat.pow_lt_pow_left lt (show 317 ≠ 0 by decide)
  rw [← pow_mul, ← pow_mul] at raw bad
  have le : level m * 317 ≤ 200 * m := Nat.div_mul_le_self _ _
  rw [Nat.mul_comm m 317] at bad
  exact not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 3) le).trans raw) bad

theorem level_rate : 309 ^ 317 ≤ 100 ^ 317 * 2 ^ 516 := by decide +kernel


theorem octave_bound (m : ℕ) :
    (cover (m+1) (level m)).card ^ 317 ≤ 224 ^ 317 * 2 ^ (316*m) := by
  let c := (cover (m+1) (level m)).card
  let a := level m
  have first : 100 ^ m * (c * 2 ^ a) ≤ 112 * 309 ^ m := by
    have h := barrier_bound (m+1) a
    rw [pow_succ', pow_succ', Nat.mul_assoc] at h
    change 100 * (100 ^ m * (c * 2 ^ a)) ≤ 36 * (309 * 309 ^ m) at h
    omega
  have tight : c ^ 317 * 2 ^ (a * 317) ≤ 112 ^ 317 * 2 ^ (516*m) := by
    have h := Nat.pow_le_pow_left first 317
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm m 317,
      pow_mul 309] at h
    have gain := Nat.pow_le_pow_left level_rate m
    rw [mul_pow, ← pow_mul 100, ← pow_mul 2] at gain
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 100 ^ (317*m) by positivity)
    rw [mul_left_comm (100 ^ (317*m)) (112 ^ 317)]
    exact h.trans (Nat.mul_le_mul_left _ gain)
  have exp : 516*m ≤ 317 + 316*m + a*317 := by unfold a level; omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ (a*317) by positivity)
  apply tight.trans
  apply (Nat.mul_le_mul_left (112 ^ 317) (Nat.pow_le_pow_right (by decide : 0 < 2) exp)).trans
  rw [pow_add, pow_add, show 224 = 112*2 by decide, mul_pow, ← mul_assoc, ← mul_assoc]


noncomputable def failed (N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter Resistant

theorem failed_iff {n N : ℕ} : n ∈ failed N ↔ n < N ∧ Resistant n := by
  classical
  simp [failed]

theorem failed_step {N m : ℕ} (hn : N ≤ 2 ^ (m+1)) :
    (failed N).card ≤ (failed (2 ^ m)).card + (cover (m+1) (level m)).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro n mem
  obtain ⟨lt, bad⟩ := failed_iff.mp mem
  by_cases low : n < 2 ^ m
  · exact mem_union_left _ (failed_iff.mpr ⟨low, bad⟩)
  · exact mem_union_right _ (bad.cover ((level_le m).trans (by omega)) (lt.trans_le hn))

private theorem combine {x y z : ℕ}
    (left : x ^ 317 ≤ 448 ^ 317 * z) (right : y ^ 317 ≤ 224 ^ 317 * z) :
    (x+y) ^ 317 ≤ 672 ^ 317 * z := by
  by_cases h : x ≤ 2*y
  · calc
      _ ≤ (3*y) ^ 317 := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := by
        rw [mul_pow, show 672 = 3*224 by decide, mul_pow, mul_assoc]
        exact Nat.mul_le_mul_left _ right
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ 317 by positivity)
    rw [← mul_pow]
    apply (Nat.pow_le_pow_left (show 2*(x+y) ≤ 3*x by omega) _).trans
    rw [mul_pow, ← mul_assoc (2 ^ 317), ← mul_pow 2 672, show 2*672 = 3*448 by decide,
      mul_pow, mul_assoc]
    exact Nat.mul_le_mul_left _ left

theorem failed_dyadic (m : ℕ) :
    (failed (2 ^ m)).card ^ 317 ≤ 448 ^ 317 * 2 ^ (316*m) := by
  induction m with
  | zero =>
    have eq : failed 1 = ∅ := by
      ext n
      rw [failed_iff]
      simp only [notMem_empty, iff_false]
      exact fun ⟨lt, h⟩ => (Nat.not_lt_of_le h.1) lt
    simp [eq]
  | succ m ih =>
    apply (Nat.pow_le_pow_left (failed_step (le_refl (2 ^ (m+1)))) _).trans
    apply (combine ih (octave_bound m)).trans
    rw [Nat.mul_succ, pow_add, mul_comm (2 ^ (316*m)), ← mul_assoc]
    exact Nat.mul_le_mul_right _ (show 672 ^ 317 ≤ 448 ^ 317 * 2 ^ 316 by decide +kernel)

/-- All positive starts below N that admit an trajectory staying at or
above its start forever, with either digit deletion allowed. The exponent is 316/317. -/
theorem failed_bound (N : ℕ) :
    (failed N).card ^ 317 ≤ 672 ^ 317 * N ^ 316 := by
  by_cases zero : N = 0
  · simp [zero, failed]
  let m := Nat.log 2 N
  have hi : N ≤ 2 ^ (m+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  apply (Nat.pow_le_pow_left (failed_step hi) _).trans
  apply (combine (failed_dyadic m) (octave_bound m)).trans
  rw [Nat.mul_comm 316 m, pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 zero) _)


/-- A direct version in terms of a simultaneous exceptional set. -/
theorem uniform_descent (N : ℕ) :
    ∃ E : Finset ℕ, E.card ^ 317 ≤ 672 ^ 317 * N ^ 316 ∧
      ∀ n < N, 0 < n → n ∉ E →
        ∀ f, f 0 = n → Follows f → ∃ i, f i < n := by
  refine ⟨_, failed_bound N, fun n lt pos out f first rule => ?_⟩
  by_contra! high
  exact out (failed_iff.mpr ⟨lt, pos, f, first, rule, high⟩)

/-- A deletion at the odd state 377 closes a loop. The same start drops
below 47 on the ordinary shortcut path. -/
def loop47 (i : ℕ) : ℕ :=
  [47,71,107,161,242,121,182,91,137,206,103,155,233,350,175,263,395,593,
    890,445,668,334,167,251,377,188,94][i % 27]'(Nat.mod_lt _ (by decide))

theorem extra_cycle : Resistant 47 ∧ orbit shortcut 54 47 = 46 := by
  have steps : ∀ i : Fin 27, Allowed (loop47 i) (loop47 (i.val+1)) ∧ 47 ≤ loop47 i := by
    unfold Allowed
    decide +kernel
  have period (i : ℕ) : loop47 (i%27) = loop47 i := by simp [loop47]
  have shift (i : ℕ) : loop47 (i%27+1) = loop47 (i+1) := by simp [loop47]
  have all (i : ℕ) : Allowed (loop47 i) (loop47 (i+1)) ∧ 47 ≤ loop47 i := by
    have h := steps ⟨i%27, Nat.mod_lt _ (by decide)⟩
    dsimp only at h
    rwa [shift, period] at h
  exact ⟨⟨by decide, loop47, rfl, fun i => .inl (all i).1, fun i => (all i).2⟩,
    by decide +kernel⟩

end Choices
end ConjectureLab.Collatz
