module

public import ConjectureLab.CollatzRouteLift
public import ConjectureLab.CollatzTiltPrescribed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous first arrival from intervals with prescribed low bits
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Partners Positions Fusion

variable {d r s z u X L D B T : ℕ}

/-- Both clocks are fixed before the target and the residue. -/
def Channels (n d t : ℕ) : Prop :=
  ∀ z, ¬3 ∣ z → ∀ c < 2^n, ∃ y, y%2^n = c ∧
    ∀ i < 2^n, Fusion.First t d (y+i) z

def Ready (n s : ℕ) : Prop :=
  ∀ c < 2^n, ∃ x < 2^(s+s), x%2^n = c ∧
    Run (s+s) x (2^n-1) ∧ oddSteps (s+s) x = s

theorem ready {q : ℕ} (p : 0 < q) (e : Tilt.threshold q ≤ n) :
    ∃ s, n ≤ s ∧ s^q ≤ n^(q+1) ∧ Ready n s := by
  obtain ⟨s,l,g,f⟩ := Tilt.uniform p e
  refine ⟨s,l,g,?_⟩
  intro c a
  obtain ⟨x,_,r,m⟩ := f n le_rfl c a
  obtain ⟨y,u,h,j⟩ := Tilt.set_counts (m x (Nat.ModEq.refl _)) le_rfl le_rfl
  exact ⟨y,u,Eq.trans (h.of_dvd (pow_dvd_pow 2 l)) r,j y (Nat.ModEq.refl _)⟩

theorem Ready.append (l : n ≤ s) (p : Ready n s) (h : Budget s d t)
    (f : ∀ z, ¬3 ∣ z → ∃ v, ¬3 ∣ v ∧ Higher T D v z) :
    Channels n (s+d+D) (s+s+t+T) := by
  intro z hz c hc
  obtain ⟨v,hv,w⟩ := f z hz
  obtain ⟨x,u,r,g,o⟩ := p c hc
  obtain ⟨y,a,m⟩ := merge_to h hv u o g
  refine ⟨y,Eq.trans (a.of_dvd (pow_dvd_pow 2 (by omega))) r,?_⟩
  intro i hi
  exact ((m i (by omega)).join w).first

/-- H pays for both the initial merger and the residue constraint. -/
def Threshold (n H : ℕ) : Prop :=
  ∀ {D T : ℕ}, H ≤ D → H+Routing.clock D ≤ T → Channels n D T

theorem threshold :
    ∃ K, ∀ {n s d t : ℕ}, n ≤ s → Ready n s → Budget s d t →
      Threshold n (K+s+s+t) := by
  obtain ⟨K,f⟩ := tails
  refine ⟨K,?_⟩
  intro n s d t l p h D T e u
  have a : s+d ≤ D := by have := h.space; omega
  have b : s+s+t ≤ T := by omega
  have g : K+Routing.clock (D-(s+d)) ≤ T-(s+s+t) := by
    unfold Routing.clock at *
    omega
  have m := p.append l h (fun _ z => f g z)
  rwa [Nat.add_sub_of_le a,Nat.add_sub_of_le b] at m

end
end ConjectureLab.Collatz.Route
