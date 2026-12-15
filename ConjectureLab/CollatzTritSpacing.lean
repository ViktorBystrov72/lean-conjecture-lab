module

public import ConjectureLab.CollatzTritInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first obstruction to arbitrarily large realizations
-/

@[expose] public section
namespace ConjectureLab.Collatz.LeadTrit

open Filter Finset Delays Rounding

noncomputable section

variable {x y t d s i k m n : ℕ}

open Real Periods Joint Savings InverseMass ResidueBounds

variable {b j : ℕ}

theorem weight_log (l : i ≤ b) (x : ℕ) :
    log (weight b x i) = b*log 3 + drift i x := by
  have e : ((b-i:ℕ):ℝ) = (b:ℝ)-i := Nat.cast_sub l
  rw [weight,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    log_mul (by positivity) (by positivity),log_pow,log_pow,drift,Nat.cast_add,e]
  push_cast
  ring

theorem below_three (u : i ≤ b) (v : j ≤ b) :
    weight b x i < 3 * weight b x j ↔ drift i x < drift j x + log 3 := by
  have p (r : ℕ) : (0:ℝ) < weight b x r := by unfold weight; positivity
  have e : weight b x i < 3*weight b x j ↔
      (weight b x i:ℝ) < 3*(weight b x j:ℝ) := by norm_cast
  rw [e,← log_lt_log_iff (p i) (by have := p j; positivity),
    log_mul (by positivity) (p j).ne',weight_log u,weight_log v]
  constructor <;> intro h <;> linarith only [h]

theorem weight_overlap (l : n+1 ≤ b) :
    Broad n x ↔ ∀ i ≤ n+1, ∀ j ≤ n+1, weight b x i < 3 * weight b x j := by
  constructor
  · intro h i hi j hj
    obtain ⟨z,a,r⟩ := broad_iff.mp h (3^b)
    have p : 0 < z := lt_of_lt_of_le (by positivity) a
    have q : b ≤ Nat.log 3 z := (Nat.le_log_iff_pow_le (by decide) p.ne').mpr a
    obtain ⟨u,v⟩ := place_bounds p
    have w := word_interval (l.trans q) u v r
    rw [below_three (hi.trans l) (hj.trans l),← below_three
      ((hi.trans l).trans q) ((hj.trans l).trans q)]
    exact lt_of_le_of_lt (w i hi).1 (w j hj).2
  intro h
  obtain ⟨i,hi,g⟩ := exists_max_image (range (n+2)) (weight b x) (by simp)
  have e := (exact_interval l).mpr (show ∀ j ≤ n+1,
      weight b x j ≤ weight b x i ∧ weight b x i < 3*weight b x j from
    fun j u => ⟨g j (mem_range.mpr (by omega)),h i (by have := mem_range.mp hi; omega) j u⟩)
  exact ⟨_,(Nat.pow_le_pow_left (by decide : 2 ≤ 3) n).trans
    ((Nat.pow_le_pow_right (by decide) (by omega : n ≤ b)).trans e.2.1),e.1⟩

theorem broad_criterion (p : 0 < x) :
    Broad n x ↔ ∀ i t : ℕ, i+t ≤ n+1 → drift t (orbit shortcut i x) < log 3 := by
  rw [weight_overlap (b:=n+1) le_rfl]
  constructor
  · intro h i t l
    have u := (below_three l (by omega : i ≤ n+1)).mp (h _ l i (by omega))
    rw [drift_add] at u
    linarith only [u]
  intro h i hi j hj
  rw [below_three hi hj]
  rcases le_total j i with e|e
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le e
    rw [drift_add]
    linarith only [h j t hi]
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le e
  rw [drift_add]
  linarith only [(drift_bounds (shortcut_positive p i) t).1,
    error_nonneg (shortcut_positive p i) t]

theorem obstruction (p : 0 < x) :
    ¬Broad n x ↔ ∃ i t : ℕ, i+t ≤ n+1 ∧ log 3 ≤ drift t (orbit shortcut i x) := by
  rw [broad_criterion p]
  push Not
  rfl

theorem small_source (h : ¬Broad n x) : x < 2^n :=
  lt_of_not_ge (fun e => h ⟨x,e,fun _ _ => rfl⟩)

end
end ConjectureLab.Collatz.LeadTrit
