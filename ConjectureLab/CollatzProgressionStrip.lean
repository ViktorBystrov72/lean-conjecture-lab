module

public import ConjectureLab.CollatzProgressionSwitch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Removing the fixed binary prefix of a progression

Write the modulus as 2^r times m. On one residue class the
first r shortcuts have a common odd count q. The output runs
through one class modulo m times 3^q with the same progression
index, and the image identity cancels a factor 2^r on both sides.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Progressions
open Finset

noncomputable section

open Positions Frontier Partners Savings

variable {m r q a n d k x y b p : ℕ}

def Out (r a : ℕ) := orbit shortcut r a

theorem prefix_out (r a : ℕ) :
    Out r a = 3^(oddSteps r a)*(a/2^r)+Out r (a%2^r) := by
  have h := orbit_shortcut_affine r (a/2^r) (a%2^r)
  rw [Nat.div_add_mod,(shortcut_digit_split r a).1] at h
  exact h

theorem strip (e : n ≡ a [MOD 2^r*m]) :
    oddSteps r n = oddSteps r a ∧
      Out r n ≡ Out r a [MOD m*3^(oddSteps r a)] := by
  have f : n%2^r=a%2^r := e.of_dvd (dvd_mul_right _ _)
  have c := (shortcut_digit_split r n).1
  rw [f,(shortcut_digit_split r a).1] at c
  have g : 2^r*(n/2^r)+a%2^r ≡ 2^r*(a/2^r)+a%2^r [MOD 2^r*m] := by
    rw [Nat.div_add_mod a,← f,Nat.div_add_mod]
    exact e
  have h := Nat.ModEq.mul_left_cancel' (Nat.two_pow_pos r).ne'
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) g)
  refine ⟨c.symm,?_⟩
  rw [prefix_out r n,prefix_out r a,f,← c,mul_comm m]
  exact (h.mul_left' _).add_right _

theorem extend_class (e : x ≡ Out r a [MOD m*3^(oddSteps r a)]) :
    ∃ n, n ≡ a [MOD 2^r*m] ∧ Out r n=x := by
  rw [prefix_out r a,← (shortcut_digit_split r a).1] at e
  obtain ⟨n,h,f⟩ := prefix_path (Nat.mod_lt a (Nat.two_pow_pos r)) (a/2^r) e
  rw [Nat.div_add_mod] at f
  exact ⟨n,f,h.1⟩

theorem strip_image (e : n ≡ a [MOD 2^r*m]) (d : ℕ) :
    orbit grow (oddSteps r a+d) n=2^r*orbit grow d (Out r n) := by
  rw [grow_add,← (strip e).1,restore,grow_scale]
  rfl

theorem strip_test (e : n ≡ a [MOD 2^r*m]) :
    ToClass (2^r*m) a (oddSteps r a+d) k n ↔
      ToClass (m*3^(oddSteps r a)) (Out r a) d k (Out r n) := by
  constructor
  · rintro ⟨y,f,g⟩
    rw [strip_image e,strip_image f,mul_left_comm (2^k)] at g
    exact ⟨_,(strip f).2,Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) g⟩
  rintro ⟨x,f,g⟩
  obtain ⟨y,h,rfl⟩ := extend_class f
  exact ⟨_,h,by rw [strip_image e,strip_image h,g,mul_left_comm (2^r)]⟩

theorem strip_add (e : n ≡ a [MOD 2^r*m]) (p : ℕ) :
    Out r (2^r*m*p+n)=m*3^(oddSteps r a)*p+Out r n := by
  unfold Out
  rw [mul_assoc,orbit_shortcut_affine,(strip e).1]
  ring

theorem shifted (e : n ≡ a [MOD 2^r*m]) (p : ℕ) :
    2^r*m*p+n ≡ a [MOD 2^r*m] :=
  (show 2^r*m*p+n ≡ n [MOD 2^r*m] from Nat.mul_add_mod _ _ _).trans e

theorem strip_period :
    Repeats (2^r*m) a a (oddSteps r a+d) k p ↔
      Repeats (m*3^(oddSteps r a)) (Out r a) (Out r a) d k p := by
  constructor
  · intro g x px e
    obtain ⟨n,h,rfl⟩ := extend_class e
    have pn : 0<n := by
      by_contra! l
      have z : Out r n=0 := by
        rw [show n=0 by omega,Out]
        simpa using (halves r 0).1
      omega
    have f := g n pn h
    rw [strip_test (shifted h p),strip_test h,strip_add h] at f
    exact f
  intro g n pn e
  rw [strip_test (shifted e p),strip_test e,strip_add e]
  exact g _ (shortcut_positive pn r) (strip e).2

theorem period (odd : ¬2 ∣ m) (h : Sharp (m*3^(oddSteps r a)) d x)
    (hd : 0<d) (hk : 0<k) (p : ℕ) :
    Repeats (2^r*m) a a (oddSteps r a+d) k p ↔ 2^(x+k) ∣ p :=
  strip_period.trans (h.period (odd_prod odd _) hd hk _ _ p)

end
end Progressions
end ConjectureLab.Collatz
