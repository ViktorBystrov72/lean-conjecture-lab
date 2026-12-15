module

public import ConjectureLab.CollatzLinearRouteBand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential multiplicity at an interval of prescribed bounded clocks
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearRoute

open Finset Route Real
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t l d r : ℕ} {a : Bool} {w v u : List Bool}
variable {e f : List ℤ} {z : ℝ}
variable {q L U N C : ℕ}

theorem bands (h : Band b d L U 1) (p : 1 ≤ q) (a : q ≤ 8)
    (g : L+6*q ≤ U) (k : ℕ) :
    Band b (d+k) (L+(6*q+2)*k) (U+(109-6*q)*k) ((2*q)^k) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    have e := Nat.mul_le_mul_right k (by omega : 6*q+2 ≤ 109-6*q)
    rw [Nat.mul_succ,Nat.mul_succ,pow_succ',← add_assoc L,← add_assoc U]
    exact next_band ih p a (by omega)

theorem start_band (g : Full n w) (ne : w ≠ []) (p : b ≤ 3*n) :
    Band b (3*w.length+1) (width w+4) (width w+56) 1 := by
  intro t l a z hz x
  obtain ⟨y,h,r⟩ := (adjustable g ne p l a).inverse (by omega) hz x
  exact ⟨{y},by simp,by simpa using And.intro r h⟩

/-- A common constant works for all eight tradeoffs between
multiplicity and the range of shortcut times. -/
theorem multiplicity :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ b d t q : ℕ, 1 ≤ b → 1 ≤ q → q ≤ 8 → C*b ≤ d →
      (6*q+2)*d+C*b ≤ t → t+C*b ≤ (109-6*q)*d →
      Many b d t ((2*q)^(d-C*b)) := by
  obtain ⟨A,u,h⟩ := full_words
  refine ⟨500*A*128,by omega,?_⟩
  intro b d t q p i j a l r
  obtain ⟨w,m,g⟩ := h (128*b) (by omega)
  rw [mul_assoc (500*A) 128,mul_assoc 500,← m] at a l r ⊢
  have v : 128*b ≤ w.length := m.symm ▸ Nat.le_mul_of_pos_left _ u
  have ne : w ≠ [] := by rintro rfl; simp at v; omega
  let k := d-(3*w.length+1)
  have k₀ : 3*w.length+1+k=d := by unfold k; omega
  have f := bands (start_band g ne (by omega : b ≤ 3*(128*b))) i j (by omega) k
  rw [k₀] at f
  have wh := (width_bounds w).2
  have low : width w+4+(6*q+2)*k ≤ t := by
    have := Nat.mul_le_mul_left (6*q+2) (by omega : k ≤ d)
    omega
  have high : t ≤ width w+56+(109-6*q)*k := by
    have s := Nat.mul_le_mul_right (3*w.length+1) (by omega : 109-6*q ≤ 109)
    rw [← k₀,mul_add] at r
    omega
  intro z hz x
  obtain ⟨S,c,W⟩ := f t low high z hz x
  exact ⟨S,(Nat.pow_le_pow_right (by omega) (by omega : d-500*w.length ≤ k)).trans c,W⟩

end
end ConjectureLab.Collatz.LinearRoute
