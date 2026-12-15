module

public import ConjectureLab.CollatzRouteError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Locating all the intervals in a single short real window
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Partners Positions Fusion

variable {d r s z u X L D B T : ℕ}

open Census Filter

def precision (d : ℕ) := Routing.clock d-d/500000

def Window (d t z x : ℕ) : Prop :=
  3^d*x ≤ 2^t*z ∧ 2^t*z < 3^d*x+2^precision d

theorem margin : ∀ᶠ d : ℕ in atTop, early d+readout d ≤ precision d := by
  filter_upwards [log_power 500000 1] with d h
  rw [pow_one] at h
  unfold precision early Routing.clock
  omega

def Windows (n d t z r : ℕ) : Prop :=
  ∃ S : Finset ℕ, 2^(d/165) ≤ S.card ∧ Apart (2^n-1) S ∧
    ∀ x ∈ S, x%2^n = r ∧ ∀ i < 2^n, Window d t z (x+i) ∧ Fusion.First t d (x+i) z

theorem locate (l : early d+readout d ≤ precision d) (a : ¬3 ∣ z)
    (f : Packed n d (early d) (2^k*z) r) : Windows n d (early d+k) z r := by
  obtain ⟨S,c,u,g⟩ := f
  refine ⟨S,c,u,fun x hx => ⟨(g x hx).1,fun i hi => ?_⟩⟩
  have p := higher_of_first ((g x hx).2 i hi)
  have q : 0 < z := by omega
  obtain ⟨b,e⟩ := p.localize q (readout_pow d).le
  have v := Nat.pow_le_pow_right (by decide : 0 < 2) l
  exact ⟨⟨b,by omega⟩,(p.halve q).first⟩

theorem windows {q : ℕ} (p : 0 < q) :
    ∀ᶠ n : ℕ in atTop, ∀ d t, n^(q+1) ≤ d^q → early d ≤ t →
      ∀ z, ¬3 ∣ z → ∀ r < 2^n, Windows n d t z r := by
  obtain ⟨D,u⟩ := eventually_atTop.1 margin
  filter_upwards [intervals p,eventually_ge_atTop D,eventually_ge_atTop 1] with n h a b
  intro d t g e z v r l
  have w : n ≤ d := (Nat.pow_le_pow_iff_left p.ne').mp
    ((Nat.pow_le_pow_right b (by omega : q ≤ q+1)).trans g)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
  exact locate (u d (by omega)) v (h d _ g le_rfl _ (Frontier.scale_unit v k) r l)

end
end ConjectureLab.Collatz.Route
