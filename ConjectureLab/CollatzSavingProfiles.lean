module

public import ConjectureLab.CollatzLocalSavingTest
public import ConjectureLab.CollatzPrimitiveReverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# No finite set of depths distinguishes components

Every finite list of saving profiles at one positive start also
occurs in each component with any prescribed leading binary block,
at every sufficiently large binary length. This includes profiles
failing an arbitrarily long initial sequence of tests.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Savings
open Finset

noncomputable section

open Partners Frontier

variable {m n k x y d r v : ℕ}

theorem same_bits (e : x ≡ y [MOD 2^r]) (l : worst d+k ≤ r) :
    Can d k x ↔ Can d k y := by
  have f := Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 l) e
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have g := Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 (by omega : k ≤ worst 0+k)) f
    change 2^k ∣ x ↔ 2^k ∣ y
    exact g.dvd_iff (dvd_refl _)
  · rw [low_bits hd x,low_bits hd y,show x%2^(worst d+k) = y%2^(worst d+k) from f]

theorem finite_profile (pn : 0 < n) (D : ℕ) :
    ∃ r : ℕ, ∀ y, y ≡ n [MOD 2^r] → ∀ d ≤ D, ∀ k, Can d k y ↔ Can d k n := by
  let f (d : ℕ) := orbit grow d n
  let K := (range (D+1)).sup f
  refine ⟨4*D+K,fun y e d l k => ?_⟩
  have b := (worst_bounds d).2
  have no : ¬Can d K n := by
    rintro ⟨z,h⟩
    have high := positive (source_pos pn h) d
    have p : orbit grow d n ≤ K := le_sup (f := f) (mem_range.mpr (by omega))
    rw [h] at p
    exact Nat.lt_two_pow_self.not_ge ((Nat.le_mul_of_pos_right _ high).trans p)
  rcases le_total k K with le | ge
  · exact same_bits e (by omega)
  · have bad := mt (same_bits (k := K) (d := d) e (by omega)).mp no
    exact iff_of_false (fun h => bad (h.down ge)) (fun h => no (h.down ge))

/-- No bound on the size of k is required. The same odd count
works for all of the lengths l. -/
theorem copy_profile (pm : 0 < m) (pn : 0 < n) (u : ¬3 ∣ v) (D : ℕ) :
    ∃ L a : ℕ, ∀ l ≥ L, ∃ y t, Path t a y v ∧ y/2^l = m ∧
      ∀ d ≤ D, ∀ k, Can d k y ↔ Can d k n := by
  obtain ⟨r,h⟩ := finite_profile pn D
  obtain ⟨L,a,p⟩ := all_lengths pm (Nat.mod_lt n (Nat.two_pow_pos r)) u
  refine ⟨L,a,fun l hl => ?_⟩
  obtain ⟨y,t,f,e,b⟩ := p l hl
  exact ⟨y,t,f,b,h y e⟩

theorem fail_run (pn : 0 < n) (run : 2^(d+1) ∣ n+1) : ¬Can d 1 n := by
  intro c
  obtain ⟨y,e⟩ := c
  obtain ⟨t,x,p⟩ := read_exists pn d
  have dv : 2^(d+1) ∣ orbit grow d n := by
    rw [e,pow_succ']
    exact Nat.mul_dvd_mul_left _ (divisible (oddSteps_le d y))
  have le := p.low pn (p.div_iff.mp dv)
  have q := meeting_odd_run_lower run (x := n) rfl
  have r := Nat.le_of_mul_le_mul_right q pn
  exact r.not_gt (Nat.pow_lt_pow_right (by decide) (by omega))

/-- Each prescribed leading block occurs on starts that reach one
but fail every saving of even one step through depth D. -/
theorem delayed_success (pm : 0 < m) (D : ℕ) :
    ∃ L, ∀ l ≥ L, ∃ y, 0 < y ∧ ReachesOne step y ∧ y/2^l = m ∧
      ∀ d ≤ D, ¬Can d 1 y := by
  let n := 2^(D+1)-1
  have a : 1 < 2^(D+1) := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega)
  have pn : 0 < n := by unfold n; omega
  have run : 2^(D+1) ∣ n+1 := by rw [show n+1=2^(D+1) by unfold n; omega]
  obtain ⟨L,b,h⟩ := copy_profile pm pn (show ¬3 ∣ 1 by decide) D
  refine ⟨L,fun l hl => ?_⟩
  obtain ⟨y,t,p,e,f⟩ := h l hl
  refine ⟨y,path_positive (by decide) p,(reachesOne_iff_shortcut _).mpr ⟨t,p.1⟩,e,?_⟩
  exact fun d le h => fail_run pn run (((f d le 1).mp h).later le)

end
end Savings
end ConjectureLab.Collatz
