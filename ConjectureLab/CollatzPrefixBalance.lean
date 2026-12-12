module

public import ConjectureLab.CollatzCrossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import ConjectureLab.CollatzSmoothPrefixes

/-!
# Binary and ternary prefix counts on a finite trajectory

Count all ternary heads of the inputs and all binary heads of
the successors of odd inputs. The difference comes entirely from
the endpoints, via the number of smooth truncations to each head.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Prefixes
open Finset

/-- Count occurrences of a positive head m after removing trailing
base-b digits. The zero input is never counted. -/
def hits (b x m : ℕ) : ℕ :=
  if 0 < x ∧ 1 < b then (if x = m then 1 else 0) + hits b (x/b) m else 0
termination_by x
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

/-- Count pairs of nonnegative exponents (i,j) for which dividing x
by 2^i 3^j and rounding down gives the prescribed positive head. -/
def probe (x m : ℕ) : ℕ :=
  if 0 < x then hits 2 x m + probe (x/3) m else 0
termination_by x
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

variable {b x m n p : ℕ}

@[simp] theorem hits_zero (b m : ℕ) : hits b 0 m = 0 := by rw [hits]; simp

@[simp] theorem probe_zero (m : ℕ) : probe 0 m = 0 := by rw [probe]; simp

theorem hits_step (hb : 1 < b) (hm : 0 < m) (x : ℕ) :
    hits b x m = (if x = m then 1 else 0) + hits b (x/b) m := by
  rcases Nat.eq_zero_or_pos x with rfl | pos
  · simp [hm.ne]
  rw [hits, ite_eq_left ⟨pos,hb⟩]

theorem hits_small (lt : x < m) (b : ℕ) : hits b x m = 0 := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rw [hits]
    split
    · next h =>
      rw [ite_eq_right lt.ne, ih (x/b) (Nat.div_lt_self h.1 h.2)
        ((Nat.div_le_self _ _).trans_lt lt), Nat.add_zero]
    · rfl

theorem hits_self (hb : 1 < b) (hm : 0 < m) : hits b m m = 1 := by
  rw [hits_step hb hm, ite_eq_left rfl, hits_small (Nat.div_lt_self hm hb), Nat.add_zero]

theorem hits_spec (hb : 1 < b) (hm : 0 < m) (x : ℕ) :
    hits b x m = 1 ↔ ∃ i : ℕ, x / b^i = m := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases eq : x = m
    · subst x
      exact iff_of_true (hits_self hb hm) ⟨0, by simp⟩
    rcases Nat.eq_zero_or_pos x with rfl | pos
    · simp [hm.ne]
    rw [hits_step hb hm, ite_eq_right eq, Nat.zero_add, ih _ (Nat.div_lt_self pos hb)]
    constructor
    · rintro ⟨i, e⟩
      exact ⟨i+1, by rw [pow_succ', ← Nat.div_div_eq_div_mul, e]⟩
    rintro ⟨i, e⟩
    cases i with
    | zero => exact (eq (by simpa using e)).elim
    | succ i => exact ⟨i, by rw [Nat.div_div_eq_div_mul, ← pow_succ', e]⟩

theorem hits_le (b x m : ℕ) : hits b x m ≤ 1 := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rw [hits]
    split
    · next h =>
      have lt := Nat.div_lt_self h.1 h.2
      split
      · next e => subst m; rw [hits_small lt, Nat.add_zero]
      · rw [Nat.zero_add]
        exact ih _ lt
    · exact Nat.zero_le _

theorem probe_third (x m : ℕ) :
    probe x m = hits 2 x m + probe (x/3) m := by
  rcases Nat.eq_zero_or_pos x with rfl | pos
  · simp
  rw [probe, ite_eq_left pos]

theorem probe_half (hm : 0 < m) (x : ℕ) :
    probe x m = hits 3 x m + probe (x/2) m := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | pos
    · simp
    rw [probe_third, hits_step (by decide : 1 < 2) hm,
      ih _ (Nat.div_lt_self pos (by decide : 1 < 3)),
      hits_step (by decide : 1 < 3) hm x, probe_third (x/2),
      Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm 3 2]
    omega

/-- The binary contribution is present only on a rise. -/
def binary (x m : ℕ) := if x % 2 = 0 then 0 else hits 2 (shortcut x) m

theorem exchange (hm : 0 < m) (x : ℕ) :
    probe x m + binary x m = hits 3 x m + probe (shortcut x) m := by
  rw [probe_half hm x, binary]
  split
  · next h => simp [shortcut, h]
  · have div : shortcut x / 3 = x / 2 := by
      rw [shortcut, ite_eq_right (by assumption)]
      omega
    rw [probe_third (shortcut x), div]
    omega


theorem segment (hm : 0 < m) (p x : ℕ) :
    probe x m + ∑ i ∈ range p, binary (orbit shortcut i x) m =
    (∑ i ∈ range p, hits 3 (orbit shortcut i x) m) + probe (orbit shortcut p x) m := by
  induction p generalizing x with
  | zero => simp [orbit]
  | succ p ih =>
    rw [sum_range_succ', sum_range_succ']
    simp only [orbit]
    have a := exchange hm x
    have b := ih (shortcut x)
    omega

/-- A leading block at any prescribed depth contributes to the boundary. -/
theorem probe_level (hm : 0 < m) {i j : ℕ}
    (e : x / (2^i * 3^j) = m) : 1 + probe (x / 3^(j+1)) m ≤ probe x m := by
  induction j generalizing x with
  | zero =>
    simp only [pow_zero, Nat.mul_one] at e
    have one := (hits_spec (by decide : 1 < 2) hm x).mpr ⟨i, e⟩
    rw [probe_third x, one, pow_one]
  | succ j ih =>
    have le := ih (x := x/3) (by
      rw [Nat.div_div_eq_div_mul, ← Nat.mul_assoc, Nat.mul_comm 3, Nat.mul_assoc, ← pow_succ']
      exact e)
    rw [Nat.div_div_eq_div_mul, ← pow_succ'] at le
    exact le.trans (by rw [probe_third x]; exact Nat.le_add_left _ _)

theorem probe_mono_depth (x m j k : ℕ) (le : j ≤ k) :
    probe (x / 3^k) m ≤ probe (x / 3^j) m := by
  induction k, le using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih =>
    apply le_trans _ ih
    rw [pow_succ, ← Nat.div_div_eq_div_mul, probe_third (x / 3^k)]
    exact Nat.le_add_left _ _

/-- No fixed positive head gives a bounded probe at large heights. -/
theorem probe_large (hm : 0 < m) (q : ℕ) :
    ∃ N, ∀ x ≥ N, q ≤ probe x m := by
  obtain ⟨L, K, good⟩ := Choices.smooth_prefix_bounded m hm
  induction q with
  | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
  | succ q ih =>
    obtain ⟨N, previous⟩ := ih
    refine ⟨max L (N * 3^(K+1)), fun x big => ?_⟩
    obtain ⟨i,j,hj,e⟩ := good x (le_of_max_le_left big)
    have step := probe_level hm e
    have h := (previous (x / 3^(K+1))
      ((Nat.le_div_iff_mul_le (by positivity)).mpr (le_of_max_le_right big))).trans
        (probe_mono_depth x m (j+1) (K+1) (by omega))
    omega


/-- On any closed walk of shortcut steps the two head counts agree. -/
theorem closed (hm : 0 < m) (back : orbit shortcut p x = x) :
    ∑ i ∈ range p, binary (orbit shortcut i x) m =
    ∑ i ∈ range p, hits 3 (orbit shortcut i x) m := by
  have h := segment hm p x
  rw [back] at h
  omega

/-- For any one positive head, the excess of binary over ternary counts
tends to infinity precisely on the escaping starts. -/
theorem escape_iff (hm : 0 < m) (x : ℕ) :
    InjectiveOrbit x ↔ ∀ q : ℕ, ∃ t, ∀ k ≥ t,
      (∑ i ∈ range k, hits 3 (orbit shortcut i x) m) + q ≤
      ∑ i ∈ range k, binary (orbit shortcut i x) m := by
  rw [injectiveOrbit_iff_escape]
  constructor
  · intro h q
    obtain ⟨N, high⟩ := probe_large hm (q + probe x m)
    obtain ⟨t, ht⟩ := h N
    refine ⟨t, fun k le => ?_⟩
    have := high _ (ht k le)
    have := segment hm k x
    omega
  intro h B
  obtain ⟨t, ht⟩ := h ((range B).sup (fun y => probe y m) + 1)
  refine ⟨t, fun k le => ?_⟩
  by_contra! lt
  have bound := le_sup (f := fun y => probe y m) (mem_range.mpr lt)
  have := ht k le
  have := segment hm k x
  omega

theorem probe_small (lt : x < m) : probe x m = 0 := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | pos
    · exact probe_zero _
    rw [probe_third, hits_small lt,
      ih _ (Nat.div_lt_self pos (by decide : 1 < 3)) ((Nat.div_le_self _ _).trans_lt lt),
      Nat.add_zero]

theorem probe_self (hm : 0 < m) : probe m m = 1 := by
  rw [probe_third, hits_self (by decide) hm, probe_small (Nat.div_lt_self hm (by decide)),
    Nat.add_zero]

private theorem two_positive (hx : 4 ≤ x) : 0 < probe x 2 := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases lt : x < 8
    · by_cases six : x < 6
      · rw [probe_half (by decide), show x/2 = 2 by omega, probe_self (by decide)]
        omega
      rw [probe_third, show x/3 = 2 by omega, probe_self (by decide)]
      omega
    rw [probe_half (by decide)]
    have := ih (x/2) (Nat.div_lt_self (by omega) (by decide)) (by omega)
    omega

/-- A single head suffices to recognize the basin of one. The only
positive endpoints of zero probe at head two are one and three. -/
theorem one_iff (hx : 0 < x) :
    ReachesOne step x ↔ ∃ p, probe x 2 +
      ∑ i ∈ range p, binary (orbit shortcut i x) 2 =
      ∑ i ∈ range p, hits 3 (orbit shortcut i x) 2 := by
  rw [reachesOne_iff_shortcut]
  constructor
  · rintro ⟨p, e⟩
    exact ⟨p, by rw [segment (by decide), e, probe_small (by decide : 1 < 2), Nat.add_zero]⟩
  rintro ⟨p, test⟩
  rw [segment (by decide)] at test
  have zero : probe (orbit shortcut p x) 2 = 0 := by omega
  have small : orbit shortcut p x < 4 := lt_of_not_ge fun le => (two_positive le).ne' zero
  have pos := shortcut_positive hx p
  have ne : orbit shortcut p x ≠ 2 := by
    intro e
    rw [e, probe_self (by decide)] at zero
    omega
  rcases (show orbit shortcut p x = 1 ∨ orbit shortcut p x = 3 by omega) with good | three
  · exact ⟨p, good⟩
  exact ⟨p+5, by rw [shortcut_orbit_add, three]; decide⟩

end Prefixes
end ConjectureLab.Collatz
