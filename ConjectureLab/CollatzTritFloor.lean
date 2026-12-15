module

public import ConjectureLab.CollatzTritError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power bounds for the smallest input forced by an obstruction
-/

@[expose] public section
namespace ConjectureLab.Collatz.LeadTrit

open Filter Finset Delays Rounding

noncomputable section

variable {x y t d s i k m n : ℕ}

open Real Periods Joint Savings InverseMass ResidueBounds

open LogTwoThree

variable {M N : ℕ}

theorem high_word (p : 0 < M) (h : ∀ i ≤ n, M ≤ orbit shortcut i x)
    (v : ¬Broad n x) :
    ∃ t d : ℕ, 0 < t ∧ t ≤ n+1 ∧ 0 < diff t d ∧ 3*M*diff t d < t := by
  have q : 0 < x := p.trans_le (h 0 (by omega))
  obtain ⟨i,t,l,e⟩ := (obstruction q).mp v
  obtain ⟨a,d,u,b⟩ := overshoot (shortcut_positive q i) e
  refine ⟨t,d,a,by omega,u,lt_of_lt_of_le
    (mul_lt_mul_of_pos_left b (by positivity : (0:ℝ) < 3*M)) (price p ?_)⟩
  intro j hj
  rw [← shortcut_orbit_add]
  exact h _ (by omega)

theorem uniform_floor (p : 0 < M) (h : ∀ i ≤ n, M ≤ orbit shortcut i x)
    (v : ¬Broad n x) : 3*M < 16*(n+1)^16 := by
  obtain ⟨t,d,l,r,u,a⟩ := high_word p h v
  have q := uniform_bound l d
  rw [abs_of_pos u] at q
  have e : (3:ℝ)*M < 16*t^16 := by
    linarith only [mul_le_mul_of_nonneg_left q (by positivity : (0:ℝ) ≤ 3*M),
      mul_lt_mul_of_pos_left a (by positivity : (0:ℝ) < 16*t^15)]
  exact lt_of_lt_of_le (by exact_mod_cast e : 3*M < 16*t^16)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left r _))

theorem finite_floor (p : 0 < M) (h : ∀ i ≤ n, M ≤ orbit shortcut i x)
    (v : ¬Broad n x) (l : n+1 < 2^2049) :
    (3*M)^2 < 256*(n+1)^5 := by
  obtain ⟨t,d,k,r,u,a⟩ := high_word p h v
  have q := finite_bound k (r.trans_lt l) d
  rw [abs_of_pos u] at q
  have b := pow_lt_pow_left₀ a (by positivity) (by decide : 2 ≠ 0)
  have e : ((3:ℝ)*M)^2 < 256*t^5 := by
    linarith only [mul_le_mul_of_nonneg_left q (by positivity : (0:ℝ) ≤ (3*M)^2),
      mul_lt_mul_of_pos_left b (by positivity : (0:ℝ) < 256*t^3)]
  exact lt_of_lt_of_le (by exact_mod_cast e : (3*M)^2 < 256*t^5)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left r _))

theorem late_words (a : InjectiveOrbit x) (n : ℕ) :
    ∃ j, ∀ i ≥ j, Broad n (orbit shortcut i x) := by
  let M := 16*(n+1)^16+1
  obtain ⟨j,h⟩ := (injectiveOrbit_iff_escape x).mp a M
  refine ⟨j,fun i l => ?_⟩
  by_contra w
  have u := uniform_floor (by unfold M; omega : 0 < M)
    (fun k _ => by rw [← shortcut_orbit_add]; exact h _ (by omega)) w
  unfold M at u
  omega

theorem escape_by_words (p : 0 < x) :
    InjectiveOrbit x ↔ ∀ n, ∃ j, ∀ i ≥ j, Broad n (orbit shortcut i x) := by
  refine ⟨late_words,fun h => ?_⟩
  by_contra r
  obtain ⟨i,k,l,u⟩ := (repeated_iff_cycle x).mp r
  let y := orbit shortcut i x
  have v : ¬InjectiveOrbit y := (repeated_iff_cycle y).mpr ⟨0,k,l,u⟩
  obtain ⟨t,b⟩ := unbounded (shortcut_positive p i) v (log 3)
  obtain ⟨j,f⟩ := h t
  have e (m : ℕ) : orbit shortcut (k*m) y = y := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Nat.mul_succ,shortcut_orbit_add,ih]; exact u
  have g : Broad t y := by
    have z := f (i+k*j) (by have := Nat.le_mul_of_pos_left j l; omega)
    rw [shortcut_orbit_add] at z
    exact e j ▸ (show Broad t (orbit shortcut (k*j) y) from z)
  exact b.not_ge ((broad_criterion (shortcut_positive p i)).mp g 0 t (by omega)).le

end
end ConjectureLab.Collatz.LeadTrit
