module

public import ConjectureLab.CollatzSyncBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditioning on arbitrary events determined by a short prefix
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

variable {f g : ℕ → ℝ}

theorem OnBits.weaken (h : OnBits s f) (l : s ≤ t) : OnBits t f :=
  fun _ _ e => h (Nat.ModEq.of_dvd (pow_dvd_pow 2 l) e)

theorem OnBits.lift (h : OnBits s f) (z r : ℕ) : f (2^s*z+r) = f r :=
  h Nat.ModEq.modulus_mul_add

theorem OnBits.avg_eq (h : OnBits s f) (l : s ≤ t) : avg t f = avg s f := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [avg_split]
  congr 1
  funext r
  simp_rw [h.lift,avg_const]

theorem OnBits.prod (h : OnBits s f) (q : OnBits s g) :
    OnBits s (fun x => f x*g x) := by
  intro x y e
  exact congrArg₂ (· * ·) (h e) (q e)

def restrict (t : ℕ) (f : ℕ → ℝ) (p : ∀ x, 0 ≤ f x) : Mass ℕ where
  val g := avg t (fun x => f x*g x)
  plus g u := by simp_rw [mul_add,Mass.plus]
  scale c g := by
    simp_rw [mul_left_comm _ c,Mass.scale]
  mono h := (avg t).mono fun x => mul_le_mul_of_nonneg_left (h x) (p x)

theorem restrict_one (t : ℕ) (p : ∀ x, 0 ≤ f x) :
    restrict t f p (fun _ => 1) = avg t f := by
  change avg t (fun x => f x*1) = _
  simp_rw [mul_one]

theorem condition (h : OnBits s f) (p : ∀ x, 0 ≤ f x) (l : s ≤ t)
    {C : ℝ} (a : ℝ) (u : ∀ r, a*avg (t-s) (fun z => g (2^s*z+r)) ≤ C) :
    a*restrict t f p g ≤ C*avg t f := by
  change a*avg t (fun x => f x*g x) ≤ _
  rw [h.avg_eq l]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [avg_split,← Mass.scale,← Mass.scale]
  apply (avg s).mono
  intro r
  simp_rw [h.lift,Mass.scale]
  have b := u r
  rw [Nat.add_sub_cancel_left] at b
  rw [mul_left_comm,mul_comm C]
  exact mul_le_mul_of_nonneg_left b (p r)

end
end ConjectureLab.Collatz.Synchronization
