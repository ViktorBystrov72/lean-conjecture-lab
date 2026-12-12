module

public import ConjectureLab.CollatzBridgeThreshold
public import ConjectureLab.CollatzSmoothPrefixes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Prescribing both ends of a binary expansion

Fix a leading block m and a trailing block c of width r. From those
starts every unit can be reached in a bounded number of shortcuts.
For each fixed unit there are also paths from starts of every large
enough binary length. The odd count stays fixed as that length varies.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Savings
open Finset

noncomputable section

open Partners Frontier

variable {m r c v : ℕ}

/-- Prepare the high block before imposing the low block. The time
bound is uniform in the target. -/
theorem prepare (pm : 0 < m) (h : ℕ) :
    ∃ K : ℕ, ∀ v : ℕ, ¬3 ∣ v → ∃ z q t d, ¬3 ∣ z ∧ Path t d z v ∧
      t ≤ K ∧ z / 3^h / 2^q = m := by
  obtain ⟨N,J,a⟩ := Choices.smooth_prefix_bounded m pm
  let b := N*3^h
  refine ⟨4*J+b,fun v u => ?_⟩
  have pv : 0 < v := by omega
  have high : N ≤ 2^b*v/3^h := (Nat.le_div_iff_mul_le (by positivity)).mpr
    (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ pv))
  obtain ⟨i,j,l,e⟩ := a _ high
  obtain ⟨s,n,p⟩ := inverse_tree (scale_unit u b) (Nat.zero_le j)
    (k := 4*j) (by omega)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < s.card by rw [n]; positivity)
  obtain ⟨uz,w⟩ := p z hz
  have f := w.join (halves b v)
  have g := (shortcut_digit_split (4*j) z).2.2
  rw [w.1,w.2] at g
  refine ⟨z,4*j+i,_,_,uz,f,by omega,?_⟩
  calc
    z / 3^h / 2^(4*j+i) = z / 2^(4*j) / 3^h / 2^i := by
      simp only [Nat.div_div_eq_div_mul,pow_add]
      rw [← mul_assoc,mul_comm (3^h)]
    _ = 2^b*v / 3^h / (2^i*3^j) := by
      rw [g]
      simp only [Nat.div_div_eq_div_mul]
      rw [mul_comm (3^j),mul_assoc,mul_comm (3^j)]
    _ = m := e

/-- Uniform in v. Both the extra time t and the odd count can be
fixed before the length parameter s is chosen. -/
theorem binary_ends (pm : 0 < m) (hc : c < 2^r) :
    ∃ K : ℕ, ∀ v : ℕ, ¬3 ∣ v → ∃ q t d, t ≤ K ∧
      ∀ s ≥ period (oddSteps r c), ∃ y, Path (r+s+t) d y v ∧
        y%2^r = c ∧ y/2^(r+s+q) = m := by
  obtain ⟨K,h⟩ := prepare pm (oddSteps r c+1)
  refine ⟨K,fun v u => ?_⟩
  obtain ⟨z,q,t,d,uz,p,l,e⟩ := h v u
  refine ⟨q,t,oddSteps r c+1+d,l,fun s hs => ?_⟩
  obtain ⟨y,a,b,f⟩ := bridge uz hc hs
  exact ⟨_,a.join p,b,by rw [pow_add 2 (r+s),← Nat.div_div_eq_div_mul,f,e]⟩

/-- Both blocks are represented at every sufficiently large length. -/
theorem all_lengths (pm : 0 < m) (hc : c < 2^r) (u : ¬3 ∣ v) :
    ∃ L d : ℕ, ∀ l ≥ L, ∃ y t, Path t d y v ∧ y%2^r = c ∧ y/2^l = m := by
  obtain ⟨_,a⟩ := binary_ends pm hc
  obtain ⟨q,t,d,_,f⟩ := a v u
  refine ⟨r+period (oddSteps r c)+q,d,fun l hl => ?_⟩
  obtain ⟨y,p,b,e⟩ := f (l-r-q) (by omega)
  exact ⟨_,_,p,b,by rwa [show r+(l-r-q)+q=l by omega] at e⟩

/-- A common exact time works for every unit as well. -/
theorem common_time (pm : 0 < m) (hc : c < 2^r) :
    ∃ T : ℕ, ∀ t ≥ T, ∀ v, ¬3 ∣ v → ∃ y d l, Path t d y v ∧
      y%2^r = c ∧ y/2^l = m := by
  obtain ⟨K,a⟩ := binary_ends pm hc
  refine ⟨r+period (oddSteps r c)+K,fun t ht v u => ?_⟩
  obtain ⟨q,j,d,l,f⟩ := a v u
  obtain ⟨y,p,b,e⟩ := f (t-r-j) (by omega)
  rw [show r+(t-r-j)+j=t by omega] at p
  exact ⟨_,_,_,p,b,e⟩

end
end Savings
end ConjectureLab.Collatz
