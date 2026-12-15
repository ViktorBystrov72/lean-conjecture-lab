module

public import ConjectureLab.CollatzRoutePhase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three independent choices of an even position per packet
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Real

open Mixing
open scoped ComplexConjugate

def triple : Sample :=
  ⟨ℕ × ℕ × ℕ, range 27 ×ˢ range 27 ×ˢ range 27,
    by exact ⟨(0,0,0),by simp⟩,
    fun p => 9*4^p.1 + 3*2^54*4^p.2.1 + 2^108*4^p.2.2⟩

theorem triple_choices (i : triple.Index) (h : i ∈ triple.points) :
    ∃ p q r : ℕ, p < 27 ∧ q < 27 ∧ r < 27 ∧
      triple.value i = 9*4^p + 3*2^54*4^q + 2^108*4^r := by
  obtain ⟨p,q,r⟩ := i
  change (p,q,r) ∈ range 27 ×ˢ range 27 ×ˢ range 27 at h
  simp only [mem_product,mem_range] at h
  exact ⟨p,q,r,h.1,h.2.1,h.2.2,rfl⟩

theorem triple_first : First triple := by
  intro i hi
  obtain ⟨p,q,r,_,_,_,e⟩ := triple_choices i hi
  rw [e]
  have s : 2^108 ≡ 1 [MOD 3] := by decide
  have u := s.mul (four_eq_one r)
  rw [one_mul] at u
  exact (show 9*4^p+3*2^54*4^q+2^108*4^r ≡ 2^108*4^r [MOD 3] by
    apply Nat.ModEq.add_left_cancel' (0:ℕ)
    exact (by unfold Nat.ModEq; omega)).trans u

theorem triple_norm (z : ℂ) :
    ‖transform triple z‖ = tone (z^9) * tone (z^(3*2^54)) * tone (z^(2^108)) := by
  rw [mul_assoc,tone,tone,tone,← norm_mul,← norm_mul]
  congr 1
  simp only [triple,transform,expect_product,expect_mul_expect,pow_add z,
    ← pow_mul z,mul_assoc]
  simp only [mul_expect]

def ensemble : List Bool → Sample
  | [] => ⟨ℕ,{0},singleton_nonempty _,fun _ => 0⟩
  | c :: w => join (ensemble w) triple (rise (c::w)) 3

theorem ensemble_first (ne : w ≠ []) : First (ensemble w) := by
  cases w with
  | nil => contradiction
  | cons c w =>
    rw [ensemble]
    intro i hi
    have f := triple_first i.2 (mem_product.mp hi).2
    obtain ⟨k,hk⟩ := rise_even (c::w)
    have g : 2^rise (c::w) ≡ 1 [MOD 3] := by
      rw [hk,pow_mul]
      exact four_eq_one k
    have z := Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left (by decide : 3 ∣ (3:ℕ)^3) ((ensemble w).value i.1))
    have d := z.add (g.mul f)
    rw [zero_add,one_mul] at d
    exact d

end
end ConjectureLab.Collatz.Route
