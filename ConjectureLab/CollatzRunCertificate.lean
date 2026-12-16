module

public import ConjectureLab.CollatzDelayPositions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A first-visit certificate with a bounded dictionary

At an odd position a cut is possible when the affine error is less than
the prescribed odd count. Between cuts the last position of a group
of h+1 odd inputs satisfies 2^b < 2*3^h. This gives a dictionary depending
only on the odd count. The chain tests arithmetic on weighted position sums.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace RunCertificate

open Positions Delays

variable {J t q d a b k x w z C u h B : ℕ}

theorem weaken (p : Pattern t q w) (l : t ≤ k) : Pattern k q w := by
  cases p with
  | nil => exact .nil _
  | snoc p r => exact p.snoc (lt_of_lt_of_le r l)

/-- Concatenating two patterns translates every position of the second. -/
theorem concat (p : Pattern a q w) (s : Pattern b h B) :
    Pattern (a+b) (q+h) (3^h*w+2^a*B) := by
  induction s with
  | nil => simpa using weaken p (Nat.le_add_right _ _)
  | @snoc k b h B s l ih =>
    have r := ih.snoc (Nat.add_lt_add_left l a)
    rw [show q+(h+1)=q+h+1 by omega]
    convert r using 1
    rw [pow_add 2, pow_succ 3]
    ring

/-- A decomposition with the additional upper bound used to decide
whether the last group can be extended. -/
inductive Tight (J : ℕ) : ℕ → ℕ → ℕ → Prop where
  | nil (t : ℕ) : Tight J t 0 0
  | push {t a q w b h B : ℕ}
      (prev : Tight J a q w) (cut : w < J*2^a)
      (entry : Pattern (b+1) (h+1) B) (odd : B%2=1)
      (span : 2^b < 2*3^h) (fits : a+b<t)
      (bound : 3^(h+1)*w+2^a*B < 3^(h+1)*(J+(h+1))*2^a) :
      Tight J t (q+(h+1)) (3^(h+1)*w+2^a*B)

/-- If the current cut is unavailable, the current gap still fits
the dictionary. No gaps or parity statistics are assumed. -/
theorem tight (p : Pattern t d z) (pos : 0<J) (le : d≤J) : Tight J t d z := by
  induction p with
  | nil => exact .nil _
  | @snoc k t d w p lt ih =>
    have prev := ih (by omega)
    by_cases cut : w < J*2^k
    · have entry : Pattern 1 1 1 := by
        simpa using (Pattern.nil 0).snoc (by decide : 0<1)
      have u : 3^(0+1)*w+2^k*1 < 3^(0+1)*(J+(0+1))*2^k := by
        rw [show (3:ℕ)^(0+1)=3 by rfl, show (0:ℕ)+1=1 by rfl, mul_one]
        linarith only [cut, show 0 < 2^k by positivity]
      simpa using Tight.push prev cut entry (by decide) (by decide)
        (by simpa using lt : k+0<t) u
    · cases prev with
      | nil => exact False.elim (cut (by positivity))
      | @push _ a q W b h B prev small entry odd span fits bound =>
        have gap : a≤k := by omega
        have decomp : 2^k = 2^a*2^(k-a) := by
          rw [← pow_add, Nat.add_sub_of_le gap]
        have size : 2^k < 2*3^(h+1)*2^a := by
          have u := Nat.mul_le_mul_right (3^(h+1)*2^a)
            (show J+(h+1) ≤ 2*J by omega)
          apply lt_of_mul_lt_mul_left _ (Nat.zero_le J)
          linarith only [u, bound, Nat.le_of_not_gt cut]
        have width : 2^(k-a)<2*3^(h+1) := by
          rw [decomp] at size
          exact lt_of_mul_lt_mul_left (by simpa only [mul_comm (2*3^(h+1))] using size)
            (Nat.zero_le (2^a))
        have ext : Pattern (k-a+1) (h+1+1) (3*B+2^(k-a)) :=
          (weaken entry (by omega : b+1 ≤ k-a)).snoc (by omega)
        have mod2 : (3*B+2^(k-a))%2=1 := by
          rw [show k-a=(k-a-1)+1 by omega, pow_succ]
          omega
        have eq : 3*(3^(h+1)*W+2^a*B)+2^k =
            3^(h+1+1)*W+2^a*(3*B+2^(k-a)) := by
          rw [decomp, pow_succ 3 (h+1)]
          ring
        have newBound : 3^(h+1+1)*W+2^a*(3*B+2^(k-a)) <
            3^(h+1+1)*(J+(h+1+1))*2^a := by
          rw [← eq, pow_succ 3 (h+1)]
          linarith only [size, bound, show 0 < 3^(h+1)*2^a by positivity]
        rw [eq, show q+(h+1)+1=q+(h+1+1) by omega]
        exact .push prev small ext mod2 width (by omega) newBound

/-- Arithmetic edges on a cut a with q odd inputs use the weighted
prefix Z. In carry notation Z = (C % 2^a) + 2^a * V. The last cut of
the chain is labeled t-2 to exclude visits after the first. -/
inductive Chain (C J : ℕ) : ℕ → ℕ → ℕ → Prop where
  | nil (t : ℕ) : Chain C J t 0 0
  | push {t a q Z b h B : ℕ}
      (prev : Chain C J a q Z) (small : Z < J*3^(J-q)*2^a)
      (residue : Z ≡ C [MOD 2^a]) (budget : q+(h+1)≤J)
      (entry : Pattern (b+1) (h+1) B) (odd : B%2=1)
      (span : 2^b < 2*3^h) (fits : a+b<t) :
      Chain C J t (q+(h+1)) (Z+2^a*(3^(J-(q+(h+1)))*B))

theorem weight (le : q+(h+1)≤J) :
    3^(J-(q+(h+1)))*(3^(h+1)*w+2^a*B) =
    3^(J-q)*w + 2^a*(3^(J-(q+(h+1)))*B) := by
  rw [mul_add, ← mul_assoc, ← pow_add,
    show J-(q+(h+1))+(h+1)=J-q by omega]
  ring

theorem Chain.pattern (p : Chain C J t q z) :
    ∃ w, Pattern t q w ∧ z=3^(J-q)*w := by
  induction p with
  | nil => exact ⟨0,.nil _,by simp⟩
  | push _ _ _ le entry _ _ fits ih =>
    obtain ⟨w,prev,rfl⟩ := ih
    exact ⟨_,weaken (concat prev entry) (by omega), (weight le).symm⟩

/-- At a proper cut the weighted prefix yields a carry satisfying both
the size restriction and the congruence in the sparse graph. -/
theorem Chain.carry (p : Chain C J a q z)
    (small : z<J*3^(J-q)*2^a) (residue : z ≡ C [MOD 2^a]) :
    ∃ V < J*3^(J-q), z=C%2^a+2^a*V ∧ 3^(J-q) ∣ C%2^a+2^a*V := by
  have m := Nat.mod_add_div z (2^a)
  unfold Nat.ModEq at residue
  rw [residue] at m
  refine ⟨z / 2^a, (Nat.div_lt_iff_lt_mul (by positivity)).mpr small, m.symm, ?_⟩
  obtain ⟨w, _, r⟩ := p.pattern
  rw [m]
  exact ⟨w,r⟩

/-- The edge equality uses only the intervening bits of C. -/
theorem carry_edge_iff (C a b V W K : ℕ) :
    C%2^a + 2^a*V + 2^a*K = C%2^(a+b) + 2^(a+b)*W ↔
    V+K = C/2^a%2^b + 2^b*W := by
  rw [pow_add, Nat.mod_mul, add_assoc, ← mul_add,
    add_assoc, mul_assoc (2^a) (2^b), ← mul_add]
  exact ⟨fun u => Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel u),
    fun u => by rw [u]⟩

theorem Tight.chain (p : Tight J t q w) (le : q≤J)
    (last : 3^(J-q)*w ≡ C [MOD 2^t]) :
    Chain C J t q (3^(J-q)*w) := by
  induction p with
  | nil => simpa using (Chain.nil (C:=C) (J:=J) _)
  | @push t a q w b h B prev cut entry odd span fits _ ih =>
    have r := Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 (by omega : a≤t)) last
    rw [weight le] at r ⊢
    have r' : 3^(J-q)*w ≡ C [MOD 2^a] := by
      unfold Nat.ModEq at r ⊢
      rw [Nat.add_mul_mod_self_left] at r
      exact r
    have u := Nat.mul_lt_mul_of_pos_left cut (by positivity : 0 < 3^(J-q))
    exact .push (ih (by omega) r') (by linarith only [u]) r' le entry odd span fits

/-- The compressed position-sum test is exact at every positive odd count. -/
theorem clock_iff_chain (p : 0<x) (pos : 0<d) :
    Clock x t d ↔ ∃ C, 3^d*x+C=2^t ∧ Chain C d (t-2) d C := by
  rw [clock_iff_sum p]
  constructor
  · rintro ⟨C,f,e⟩
    have a := (tight f pos le_rfl).chain (C:=C) le_rfl (by simp [Nat.ModEq])
    exact ⟨C,e,by simpa using a⟩
  · rintro ⟨C,e,f⟩
    obtain ⟨w,l,r⟩ := f.pattern
    simp only [Nat.sub_self, pow_zero, one_mul] at r
    exact ⟨w,l,r ▸ e⟩

theorem arrival_of_chain (p : 0<x) (e : 3^d*x+C=2^t)
    (f : Chain C d (t-2) d C) : Arrival x (t+d) := by
  obtain ⟨w,l,r⟩ := f.pattern
  simp only [Nat.sub_self, pow_zero, one_mul] at r
  exact (sum_formula p).mpr ⟨t,d,w,rfl,l,r ▸ e⟩

end RunCertificate
end ConjectureLab.Collatz
