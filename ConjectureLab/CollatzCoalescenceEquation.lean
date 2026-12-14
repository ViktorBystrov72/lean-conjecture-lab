module

public import ConjectureLab.CollatzCoalescenceProgressions
import Mathlib.Tactic.Linarith

/-!
# Keeping the offset when a meeting is moved to a common prefix length
-/

@[expose] public section
namespace ConjectureLab.Collatz.Coalescence

open Partners

open Census Fusion Frontier

variable {L t h p a x y k : ℕ}

def Ready (L k p a : ℕ) := ∃ s ≤ k, Run s a L ∧ oddSteps s a = p

theorem offset_eq (b : x ≡ a [MOD 2^t]) (e : oddSteps t a = p) :
    2^t * orbit shortcut t x + 3^p*a = 2^t * orbit shortcut t a + 3^p*x := by
  have g (w : ℕ) (u : w%2^t=a%2^t) :
      orbit shortcut t w = 3^p*(w/2^t)+orbit shortcut t (a%2^t) := by
    conv_lhs => rw [← Nat.div_add_mod w (2^t)]
    rw [orbit_shortcut_affine,u,(shortcut_digit_split t a).1,e]
  have u := Nat.div_add_mod x (2^t)
  rw [show x%2^t=a%2^t from b] at u
  rw [g x b,g a rfl]
  linarith only [congrArg (fun z => 3^p*z) u,
    congrArg (fun z => 3^p*z) (Nat.div_add_mod a (2^t))]

theorem count_eq (b : x ≡ a [MOD 2^t]) : oddSteps t x = oddSteps t a := by
  rw [← (shortcut_digit_split t x).1,← (shortcut_digit_split t a).1,
    show x%2^t=a%2^t from b]

theorem strip {s : ℕ} (l : s ≤ k) (v : oddSteps s x = p)
    (z : 2^s * orbit shortcut s x = 2^k*y) : Path k p x y := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [pow_add,mul_assoc] at z
  have m : Path s p x (2^n*y) := ⟨Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) z,v⟩
  exact m.join (halves n y)

theorem small_congr {s : ℕ} (v : s ≤ h) (l : s ≤ k)
    (e : 2^k*y+3^p*a = 2^h*orbit shortcut h a+3^p*x) : x ≡ a [MOD 2^s] := by
  have u (i z : ℕ) (w : s ≤ i) : 2^i*z ≡ 0 [MOD 2^s] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ w) _)
  apply Nat.ModEq.cancel_left_of_coprime (Routing.pow32 p s).symm
  have g := (u h (orbit shortcut h a) v).add_right (3^p*x)
  have f := (u k y l).add_right (3^p*a)
  rw [← e,zero_add] at g
  rw [zero_add] at f
  exact g.symm.trans f

theorem from_equation (r : Run h a L) (u : oddSteps h a = p) (w : Ready L k p a)
    (e : 2^k*y+3^p*a = 2^h*orbit shortcut h a+3^p*x) : x ∈ windows L k p y := by
  have v : ∃ s ≤ h, s ≤ k ∧ Run s a L ∧ oddSteps s a = p := by
    rcases le_total h k with l|l
    · exact ⟨h,le_rfl,l,r,u⟩
    obtain ⟨s,b,c,d⟩ := w
    exact ⟨s,b.trans l,b,c,d⟩
  obtain ⟨s,j,l,b,d⟩ := v
  have m := small_congr j l e
  have f := offset_eq m d
  have z : 2^s*orbit shortcut s a = 2^h*orbit shortcut h a := by
    rw [← restore,← restore,d,u]
  rw [z,← e] at f
  exact windows_path.mpr ⟨strip l ((count_eq m).trans d) (Nat.add_right_cancel f),
    (b.congr m).next l⟩

end ConjectureLab.Collatz.Coalescence
