module

public import ConjectureLab.CollatzItineraryForcing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# One ternary cylinder for each admissible list

Specify the left endpoint on the common ternary grid and one
additional ternary zero. All sufficiently deep tails give the same
visits, regardless of the binary digits and the odd-step counts.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Itinerary
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions

def Reads (x a : ℕ) (v : List ℕ) := ∃ c w, v=c::w ∧ Chain x a c w

variable {x a c n z : ℕ} {w v : List ℕ} {l r : ℚ}

theorem deep_high (deep : 24*n+13 ≤ a) (lo : 3^a ≤ x) :
    ∀ k ≤ 38*n, 8192 ≤ path x k := by
  intro k h
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos k)
  calc
    2^k*8192 ≤ 2^(38*n)*2^13 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h) (by decide)
    _ ≤ 3^(24*n+13) := by
      rw [pow_mul,pow_add,pow_mul]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (by decide)
    _ ≤ 3^a := Nat.pow_le_pow_right (by decide) deep
    _ ≤ x := lo
    _ ≤ 3^oddSteps k x*x := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ _ := (shortcut_envelope k x).1

theorem Cell.seed (g : Cell c w l r) (good : l < r) :
    ∃ z : ℕ, 0 < z ∧ ∀ A x : ℕ, 24*w.length+12 ≤ A → x/3^A=z →
      Chain x (A+(24*w.length+1)) c w := by
  have gap := g.grid.1.gap g.grid.2 good
  obtain ⟨z,p⟩ := g.grid.1
  have zl : 0 < l := lt_of_lt_of_le
    (by exact_mod_cast (small_words c g.bounds.1).1 : (0:ℚ) < c) g.bounds.2.1
  have pz : 0 < z := by
    have zq : (0:ℚ) < z := p ▸ (by positivity : (0:ℚ) < 3^(24*w.length)*l)
    exact_mod_cast zq
  refine ⟨3*z,by omega,fun A x large h => ?_⟩
  have lo : (3:ℚ)^(A+(24*w.length+1))*l ≤ x := by
    rw [pow_add,pow_succ',mul_assoc,mul_assoc,p]
    exact_mod_cast (cylinder_bounds h).1
  have hi : (x:ℚ)+margin w.length ≤ 3^(A+(24*w.length+1))*r := by
    rw [pow_add,pow_succ',mul_assoc,mul_assoc]
    have ub : (x:ℚ) < 3^A*(3*z+1 : ℚ) := by
      exact_mod_cast (show x < 3^A*(3*z+1) from (cylinder_bounds h).2)
    have le : margin w.length ≤ 3^A :=
      pow_le_pow_right₀ (by decide : (1:ℚ) ≤ 3) (by omega)
    rw [p] at gap
    linarith only [ub,le,mul_le_mul_of_nonneg_left gap (by positivity : (0:ℚ) ≤ 3^A),
      (by positivity : (0:ℚ) < 3^A)]
  have first := g.head lo hi
  have big : 3^(A+(24*w.length+1)) ≤ x :=
    (Nat.le_mul_of_pos_right _ (small_words _ g.bounds.1).1).trans (cylinder_bounds first).1
  exact g.force (by omega) lo hi (deep_high (by omega) big)

theorem forcing_head (m : v ∈ catalogue (n+1)) :
    ∃ z : ℕ, 0 < z ∧ ∀ A x : ℕ, 24*n+12 ≤ A → x/3^A=z →
      Reads x (A+(24*n+1)) v := by
  obtain ⟨_,q,u,rfl⟩ := mem_catalogue m
  obtain ⟨l,r,g,a,b⟩ := route_cell u n
  obtain ⟨z,p,h⟩ := g.seed (a.trans_lt b)
  rw [route_length] at h
  exact ⟨z,p,fun A x l u => ⟨_,_,rfl,h A x l u⟩⟩

theorem Reads.listed (h : Reads x a v) (length : v.length=n+1) (deep : 48*n ≤ a) :
    v ∈ catalogue (n+1) := by
  obtain ⟨c,w,rfl,q⟩ := h
  rw [List.length_cons] at length
  rw [← Nat.succ.inj length] at deep ⊢
  exact q.listed deep


end
end Itinerary
end ConjectureLab.Collatz
