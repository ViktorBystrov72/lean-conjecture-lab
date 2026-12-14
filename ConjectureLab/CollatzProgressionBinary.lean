module

public import ConjectureLab.CollatzProgressionOdd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Prescribing an arbitrary residue with a common exact time

An r-bit prefix forces q odd inputs, where q depends on the
residue. Its output fixes a class modulo 3^q times the odd
part. The same budget handles every q and a final supply
of r minus q odd inputs makes the total independent of q.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Progressions
open Finset

noncomputable section

open Positions Frontier Partners Savings

variable {m d t v a b x y j s c r h : ℕ}

theorem prefix_path (hc : c < 2^r) (z : ℕ)
    (e : y ≡ 3^(oddSteps r c)*z+orbit shortcut r c [MOD m*3^(oddSteps r c)]) :
    ∃ w, Path r (oddSteps r c) w y ∧ w ≡ 2^r*z+c [MOD 2^r*m] := by
  let q := oddSteps r c
  let k := orbit shortcut r c
  have l : k < 3^q := by
    simpa using shortcut_block_lt (s := r) (v := 1) (m := c) (by simpa)
  have b : y ≡ 3^q*z+k [MOD 3^q] := e.of_dvd (dvd_mul_left _ _)
  have g : y%3^q=k := Eq.trans b ((Nat.mul_add_mod _ _ _).trans (Nat.mod_eq_of_lt l))
  have f := Nat.div_add_mod y (3^q)
  rw [g] at f
  refine ⟨2^r*(y/3^q)+c,?_,?_⟩
  · simp only [Path,orbit_shortcut_affine,oddSteps_affine]
    exact ⟨f,trivial⟩
  · have u : 3^q*(y/3^q)+k ≡ 3^q*z+k [MOD 3^q*m] := by rw [f,mul_comm (3^q) m]; exact e
    have h := Nat.ModEq.mul_left_cancel' (show 3^q ≠ 0 by positivity)
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl k) u)
    exact (h.mul_left' (2^r)).add_right c

theorem Routes.binary (f : Routes (m*3^r) d t) :
    Routes (2^r*m) (r+d) (5*r+t) := by
  intro v u b
  let c := b%2^r
  let z := b/2^r
  let q := oddSteps r c
  have l : q ≤ r := oddSteps_le r c
  have a := f.divide (mul_dvd_mul_left m (Nat.pow_dvd_pow 3 l))
  obtain ⟨y,p,e⟩ := a.extra (show 4*(r-q) ≤ 4*r by omega) v u (3^q*z+orbit shortcut r c)
  obtain ⟨w,g,b'⟩ := prefix_path (Nat.mod_lt b (Nat.two_pow_pos r)) z e
  have r₀ : 2^r*z+c=b := Nat.div_add_mod _ _
  have full : Path (r+(t+4*r)) (q+(d+(r-q))) w v := g.join p
  rw [show r+(t+4*r)=5*r+t by omega,show q+(d+(r-q))=r+d by omega] at full
  exact ⟨w,full,by rw [← r₀]; exact b'⟩

theorem general (odd : ¬2 ∣ m) (u : ¬3 ∣ m) (size : m ≤ 3^j)
    (ph : 0<h) (l : a+r ≤ 7*h) :
    Routes (2^r*(m*3^a)) (r+(2*j+5)) (5*r+length m h j) := by
  have g := mixed odd u size ph l
  rw [pow_add,← mul_assoc] at g
  exact g.binary

end
end Progressions
end ConjectureLab.Collatz
