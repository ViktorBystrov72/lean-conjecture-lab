module

public import ConjectureLab.CollatzPartnerBlocks
public import ConjectureLab.CollatzCompression
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

/-!
# Counted meetings under an expanding integer map

With the powers of two restored after each shortcut step, only the odd
steps move the state. One odd step acts by x ↦ 3x + lowbit(x), where
lowbit is the largest power of two dividing the positive input.
-/


@[expose] public section
namespace ConjectureLab.Collatz
namespace Partners
open Finset

variable {n x y d k t : ℕ}

/-- The expanding map, extended by zero at zero. -/
def grow (n : ℕ) : ℕ := if n = 0 then 0 else 3*n + 2^n.factorization 2

theorem grow_odd (odd : n % 2 = 1) : grow n = 3*n+1 := by
  have h : ¬2 ∣ n := by omega
  simp [grow,show n ≠ 0 by omega,Nat.factorization_eq_zero_of_not_dvd h]

theorem grow_double (n : ℕ) : grow (2*n) = 2*grow n := by
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · simp [grow]
  have eq : (2*n).factorization 2 = 1 + n.factorization 2 := by
    rw [Nat.factorization_mul (by decide) pos.ne',Finsupp.add_apply,Nat.prime_two.factorization_self]
  rw [grow,grow,ite_eq_right (by omega),ite_eq_right (by omega),eq,pow_add]
  ring

theorem grow_scale (d k n : ℕ) :
    orbit grow d (2^k*n) = 2^k * orbit grow d n := by
  have h (a b : ℕ) : grow (2^a*b) = 2^a * grow b := by
    induction a with
    | zero => simp
    | succ i ih => rw [pow_succ',mul_assoc,grow_double,ih,mul_assoc]
  induction d generalizing n with
  | zero => rfl
  | succ d ih => rw [orbit,h,ih,orbit]

theorem grow_add (d e n : ℕ) :
    orbit grow (d+e) n = orbit grow e (orbit grow d n) := by
  induction d generalizing n with
  | zero => simp [orbit]
  | succ d ih =>
    rw [show d+1+e = d+e+1 by omega]
    exact ih (grow n)

/-- The integer state after d odd inputs does not depend on how many
following halvings the shortcut clock includes. -/
theorem restore (t n : ℕ) :
    orbit grow (oddSteps t n) n = 2^t*orbit shortcut t n := by
  induction t generalizing n with
  | zero => simp [oddSteps,orbit]
  | succ t ih =>
    have double (a v : ℕ) : orbit grow a (2*v) = 2*orbit grow a v := by
      simpa only [pow_one] using grow_scale a 1 v
    change _ = 2^(t+1)*orbit shortcut t (shortcut n)
    rw [oddSteps,pow_succ',mul_assoc,← ih]
    by_cases e : n % 2 = 0
    · rw [ite_eq_left e,Nat.add_zero,← double,show 2 * shortcut n = n by
        simp [shortcut,e]; omega]
    · have step : grow n = 2*shortcut n := by
        rw [grow_odd (by omega)]
        simp [shortcut,e]
        omega
      rw [ite_eq_right e,orbit,step,double]

theorem odd_clock (pos : 0 < n) (d : ℕ) : ∃ t, oddSteps t n = d := by
  induction d with
  | zero => exact ⟨0,rfl⟩
  | succ d ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨k,m,u,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd
      (shortcut_positive pos t).ne' 2 (by decide)
    have p := (halves k m).join (show Path 1 1 m (shortcut m) by
      simp [Path,orbit,oddSteps,show m%2 = 1 by omega])
    refine ⟨t+(k+1),?_⟩
    rw [oddSteps_add,ht,eq,p.2,zero_add]

private theorem align {s : ℕ} (le : s ≤ t) (hx : oddSteps s x = d)
    (hy : oddSteps t y = d) (eq : orbit grow d x = orbit grow d y) :
    Meet t x y := by
  have h : 2^s * orbit shortcut s x = 2^t * orbit shortcut t y := by
    rw [← restore,← restore,hx,hy,eq]
  have split : s+(t-s) = t := by omega
  have scaled : orbit shortcut s x = 2^(t-s)*orbit shortcut t y := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos s)
    rwa [← Nat.mul_assoc, ← pow_add, split]
  have p : Path s d x (2^(t-s)*orbit shortcut t y) := ⟨scaled,hx⟩
  have q := p.join (halves (t-s) (orbit shortcut t y))
  rw [split,Nat.add_zero] at q
  exact ⟨q.1,q.2.trans hy.symm⟩

/-- Time equality with the expanding map is equivalent to equality
of both shortcut labels at a common time. -/
theorem together_iff_grow (px : 0 < x) (py : 0 < y) :
    Together x y ↔ ∃ d, orbit grow d x = orbit grow d y := by
  constructor
  · rintro ⟨t,p⟩
    exact ⟨oddSteps t x,by rw [restore,p.2,restore,p.1]⟩
  · rintro ⟨d,eq⟩
    obtain ⟨s,hx⟩ := odd_clock px d
    obtain ⟨t,hy⟩ := odd_clock py d
    rcases le_total s t with le | le
    · exact ⟨t,align le hx hy eq⟩
    · have h := align le hy hx eq.symm
      exact ⟨s,h.1.symm,h.2.symm⟩

theorem reaches_iff_grow (pos : 0 < n) :
    ReachesOne step n ↔ ∃ d k, orbit grow d n = 2^k := by
  rw [reachesOne_iff_shortcut]
  constructor
  · rintro ⟨t,p⟩
    exact ⟨oddSteps t n,t,by rw [restore,p,mul_one]⟩
  · rintro ⟨d,k,h⟩
    obtain ⟨t,ht⟩ := odd_clock pos d
    have eq : 2^t*orbit shortcut t n = 2^k := by rw [← restore,ht,h]
    have le : t ≤ k := by
      have a := Nat.le_mul_of_pos_right (2^t) (shortcut_positive pos t)
      rw [eq] at a
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp a
    have v : orbit shortcut t n = 2^(k-t)*1 := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos t)
      rw [eq,mul_one,← pow_add,Nat.add_sub_of_le le]
    exact ⟨t+(k-t),by rw [shortcut_orbit_add,v,(halves (k-t) 1).1]⟩

end Partners
end ConjectureLab.Collatz
