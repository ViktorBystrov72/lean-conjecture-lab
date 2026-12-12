module

public import ConjectureLab.CollatzSmoothPrefixes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import ConjectureLab.CollatzEscape

/-!
# A binary head criterion for unboundedness

A single high endpoint forces every prescribed binary head, via a
cancellation of ternary suffixes. In the ordinary problem the only
deletions we need are a final string of halvings, after true shortcut
steps. For optional binary deletion we get a reachability dichotomy.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Choices

/-- The initial binary digits of a true orbit state form the integer m.
Taking no digits away is allowed. -/
def Head (n m : ℕ) : Prop := ∃ t i : ℕ, orbit shortcut t n / 2 ^ i = m

/-- Reachability using shortcuts and optional binary deletions only. -/
def Visits (n m : ℕ) : Prop := ∃ t, Walk t n m

theorem Walk.halves (t n : ℕ) : Walk t n (n / 2 ^ t) := by
  induction t generalizing n with
  | zero => simp [Walk]
  | succ t ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    exact ⟨_, .inl rfl, ih _⟩

theorem Head.visits {n m : ℕ} (h : Head n m) : Visits n m := by
  obtain ⟨t, i, rfl⟩ := h
  exact ⟨_, (usual t n).append (Walk.halves i _)⟩

/-- Ternary truncation at the end can be replaced by harmless binary
deletions following an earlier state of the true trajectory. -/
theorem Head.third {n m : ℕ} (h : Head n m) (grow : n < m) : Head n (m/3) := by
  obtain ⟨t, i, rfl⟩ := h
  have high : n < orbit shortcut t n := grow.trans_le (Nat.div_le_self _ _)
  have one : 1 ≤ oddSteps t n := by
    by_contra! lt
    have small := (shortcut_digit_split t n).2.2
    rw [show oddSteps t n = 0 by omega, pow_zero, Nat.div_one] at small
    exact not_lt_of_ge (small ▸ (Nat.div_le_self n (2 ^ t))) high
  obtain ⟨p, s, len, odd⟩ := oddSteps_suffix one
  have split := (shortcut_digit_split s (orbit shortcut p n)).2.2
  rw [odd, pow_one, ← shortcut_orbit_add, ← len] at split
  exact ⟨p, s+i, by rw [pow_add, ← Nat.div_div_eq_div_mul, split,
    Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]⟩

theorem Head.half {n m : ℕ} (h : Head n m) : Head n (m/2) := by
  obtain ⟨t, i, rfl⟩ := h
  exact ⟨t, i+1, by rw [pow_succ, Nat.div_div_eq_div_mul]⟩

theorem Walk.cancel_third {n m t : ℕ} (h : Walk t n m) :
    Walk t n (m/3) ∨ m = n / 2 ^ t := by
  induction t generalizing n with
  | zero => right; rw [Walk] at h; simp [h]
  | succ t ih =>
    obtain ⟨z, step, rest⟩ := h
    rcases ih rest with same | none
    · exact .inl ⟨_, step, same⟩
    rcases step with rfl | ⟨odd, rfl⟩
    · exact .inr (by rw [none, pow_succ', Nat.div_div_eq_div_mul])
    · left
      rw [none, Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ t), ← Nat.div_div_eq_div_mul,
        show (3*n+1)/2/3 = n/2 by omega, Nat.div_div_eq_div_mul, ← pow_succ']
      exact Walk.halves _ _

theorem Visits.third {n m : ℕ} (h : Visits n m) (grow : n < m) : Visits n (m/3) := by
  obtain ⟨t, path⟩ := h
  rcases path.cancel_third with hit | small
  · exact ⟨t, hit⟩
  · exact (not_lt_of_ge (small ▸ (Nat.div_le_self n (2 ^ t))) grow).elim

theorem Visits.half {n m : ℕ} (h : Visits n m) : Visits n (m/2) := by
  obtain ⟨t, path⟩ := h
  exact ⟨t+1, path.append ⟨m/2, .inl rfl, rfl⟩⟩


/-- A set closed under binary prefixes and under ternary truncation
above n has either bounded support or every possible member. -/
structure Truncations (n : ℕ) (P : ℕ → Prop) : Prop where
  half : ∀ x, P x → P (x/2)
  third : ∀ x, P x → n < x → P (x/3)

theorem Truncations.twos {n x : ℕ} {P : ℕ → Prop} (h : Truncations n P)
    (px : P x) (i : ℕ) : P (x / 2 ^ i) := by
  induction i with
  | zero => simpa using px
  | succ i ih => rw [pow_succ, ← Nat.div_div_eq_div_mul]; exact h.half _ ih

theorem Truncations.threes {n x : ℕ} {P : ℕ → Prop} (h : Truncations n P)
    (px : P x) (j : ℕ) (big : n < x / 3 ^ j) : P (x / 3 ^ j) := by
  induction j with
  | zero => simpa using px
  | succ j ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul] at big ⊢
    have less := big.trans_le (Nat.div_le_self _ _)
    exact h.third _ (ih less) less

theorem Truncations.threshold {n : ℕ} {P : ℕ → Prop} (h : Truncations n P) (m : ℕ) :
    ∃ B : ℕ, ∀ x ≥ B, P x → P m := by
  have posCase (u : ℕ) (pos : 0 < u) : ∃ B : ℕ, ∀ x ≥ B, P x → P u := by
    let v := u * 2 ^ n
    have big : n < v := (Nat.lt_two_pow_self).trans_le (Nat.le_mul_of_pos_left _ pos)
    obtain ⟨B, bound⟩ := smooth_prefix v (by omega)
    refine ⟨B, fun x high px => ?_⟩
    obtain ⟨i, j, eq⟩ := bound x high
    rw [← Nat.div_div_eq_div_mul] at eq
    have pv := h.threes (h.twos px i) j (eq.symm ▸ big)
    rw [eq] at pv
    have pu := h.twos pv n
    rwa [show v = u * 2 ^ n by rfl, Nat.mul_div_cancel _ (by positivity)] at pu
  rcases Nat.eq_zero_or_pos m with rfl | pos
  · obtain ⟨B, hb⟩ := posCase 1 (by decide)
    exact ⟨B, fun x high px => h.half 1 (hb x high px)⟩
  exact posCase m pos

theorem Truncations.unbounded_iff {n : ℕ} {P : ℕ → Prop} (h : Truncations n P) :
    (∀ B : ℕ, ∃ x ≥ B, P x) ↔ ∀ m, P m := by
  constructor
  · intro large m
    obtain ⟨B, bound⟩ := h.threshold m
    obtain ⟨x, hi, px⟩ := large B
    exact bound x hi px
  · exact fun all B => ⟨B, le_rfl, all B⟩

theorem head_truncations (n : ℕ) : Truncations n (Head n) :=
  ⟨fun _ h => h.half, fun _ h => h.third⟩

theorem visit_truncations (n : ℕ) : Truncations n (Visits n) :=
  ⟨fun _ h => h.half, fun _ h => h.third⟩

theorem visits_unbounded_iff (n : ℕ) :
    (∀ B, ∃ x ≥ B, Visits n x) ↔ ∀ m, Visits n m :=
  (visit_truncations n).unbounded_iff

theorem bounded_of_repeat {n : ℕ} (rep : ¬InjectiveOrbit n) :
    ∃ B : ℕ, ∀ t, orbit shortcut t n ≤ B := by
  obtain ⟨i, k, long, loop⟩ := (repeated_iff_cycle n).mp rep
  refine ⟨(Finset.range (i+k)).sup (fun t => orbit shortcut t n), fun t => ?_⟩
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases lt : t < i+k
    · exact Finset.le_sup (f := fun t => orbit shortcut t n) (Finset.mem_range.mpr lt)
    let s := t - (i+k)
    have eq : orbit shortcut t n = orbit shortcut (i+s) n := by
      calc
        _ = orbit shortcut (i+k+s) n := by congr 1; unfold s; omega
        _ = _ := by rw [shortcut_orbit_add, shortcut_orbit_add i k, loop, shortcut_orbit_add]
    rw [eq]
    exact ih (i+s) (by unfold s; omega)

/-- For the true shortcut orbit the test allows deletions only at the
end. Reaching every head is equivalent to escape from that same start. -/
theorem injective_iff_heads (n : ℕ) :
    InjectiveOrbit n ↔ ∀ m : ℕ, Head n m := by
  constructor
  · intro inj
    apply (head_truncations n).unbounded_iff.mp
    intro B
    obtain ⟨t, beyond⟩ := (injectiveOrbit_iff_escape n).mp inj B
    exact ⟨_, beyond t le_rfl, t, 0, by simp⟩
  · intro all
    by_contra rep
    obtain ⟨B, bound⟩ := bounded_of_repeat rep
    obtain ⟨t, i, eq⟩ := all (B+1)
    have small := (Nat.div_le_self (orbit shortcut t n) (2 ^ i)).trans (bound t)
    omega

theorem noEscape_iff_missing_head :
    NoEscape ↔ ∀ n : ℕ, 0 < n → ∃ m : ℕ, ¬ Head n m := by
  simp only [NoEscape, injective_iff_heads, not_forall]

end Choices
end ConjectureLab.Collatz
