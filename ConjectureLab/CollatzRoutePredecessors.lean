module

public import ConjectureLab.CollatzRouteCoverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strictly increasing inverse paths with every exponent between two and 108
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Partners Positions Fusion

variable {d r s z u X L D B T : ℕ}

/-- Reading backwards from v, each edge moves to a strictly larger
integer z = (2^e v - 1) / 3. The parameters t and d record the
sum of the exponents and the number of edges. -/
inductive Inverse : ℕ → ℕ → ℕ → ℕ → Prop where
  | root (v : ℕ) : Inverse 0 0 v v
  | add {v y z k d e : ℕ} (prev : Inverse k d y z) (lo : 2 ≤ e) (hi : e ≤ 108)
      (inc : v < z) (edge : 3*z+1 = 2^e*v) : Inverse (k+e) (d+1) y v

theorem increase (p : 0 < z) (q : 2 ≤ k) (a : 3 ≤ k ∨ 1 < z)
    (e : 3*x+1 = 2^k*z) : z < x := by
  rcases a with a|a
  · have h := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0 < 2) a)
    rw [show 2^3 = 8 by rfl] at h
    omega
  have h := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0 < 2) q)
  rw [show 2^2 = 4 by rfl] at h
  omega

theorem Spaced.realize (h : Spaced s t d u) (l : 2 ≤ s) (p : 0 < z)
    (a : 3 ≤ s ∨ 1 < z) (e : 3^d*x+u ≡ 2^t*z [MOD 3^(b+d)]) :
    ∃ y, Inverse t d y z ∧ y ≡ x [MOD 3^b] := by
  induction h generalizing z with
  | nil =>
    rw [pow_zero,one_mul,add_zero,Nat.add_zero,pow_zero,one_mul] at e
    exact ⟨_,.root _,e.symm⟩
  | @snoc s k t d u _ lo hi ih =>
    obtain ⟨j,rfl⟩ : ∃ j, t = k+(j+1) := ⟨t-k-1,by omega⟩
    rw [pow_succ' 3 d,mul_assoc,← add_assoc b,← add_assoc (3*_),← mul_add] at e
    obtain ⟨v,_,q,f⟩ := peel e
    have g := increase p (by omega) (by omega) f
    obtain ⟨y,h,r⟩ := ih le_rfl (by omega) (.inr (by omega)) q
    exact ⟨_,h.add (by omega) (by omega) g f,r⟩

theorem Covers.inverse (h : Covers b d t) (p : 0 < d) (a : ¬3 ∣ z) (x : ℕ) :
    ∃ y, Inverse t d y z ∧ y ≡ x [MOD 3^b] := by
  obtain ⟨r,_,e⟩ := Routing.mod_solve (b+d) 1 (3^d*x) (by simp) (2^t*z)
  rw [one_mul] at e
  have q := mt (e.dvd_iff (dvd_pow_self 3 (by omega))).mp (Frontier.scale_unit a t)
  have g : 3 ∣ 3^d*x := dvd_mul_of_dvd_left (dvd_pow_self 3 p.ne') _
  obtain ⟨u,h,f⟩ := h r (by omega)
  exact h.realize (by decide) (by omega) (.inl le_rfl) ((f.add_left _).trans e)

end
end ConjectureLab.Collatz.Route
