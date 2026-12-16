module

public import ConjectureLab.CollatzSevenBound
public import ConjectureLab.CollatzHeightCeiling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The cost of returns and paradoxical segments

The length counts ordinary steps. It suffices that the endpoint is at
least the initial value while the multiplicative coefficient is at most one.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Seven
noncomputable section
open Finset Real Periods

variable {x k t d i j : ℕ}

def deadline : ℕ := 169239080334*13+17026679261*6

private theorem index_limit (w : k < deadline) (a : k = t+d)
    (v : t = 103768467013*i + 10439860591*j)
    (b : d = 65470613321*i + 6586818670*j)
    (m : 10890332518*i ≤ 23902553859*j) : i ≤ 2*j := by
  unfold deadline at w
  by_contra! r
  have s := Nat.succ_le_of_lt r
  by_cases c : j ≤ 5
  · linarith only [s,c,m]
  have h : 6 ≤ j := by omega
  linarith only [s,h,w,a,v,b]

private theorem size_limit (w : k < deadline) (a : k = t+d)
    (v : t = 103768467013*i + 10439860591*j)
    (b : d = 65470613321*i + 6586818670*j) : d ≤ 10^12 := by
  unfold deadline at w
  linarith only [w,a,v,b,Nat.zero_le i,Nat.zero_le j]

theorem lattice_lower (p : 0 < k) (w : k < deadline) (a : k = t+d)
    (g : 0 ≤ (H:ℝ)*gap t d) (q : (H:ℝ)*gap t d ≤ (d:ℝ)/3) :
    0 < d ∧ d ≤ 10^12 ∧ 6365666400 ≤ 3*(H:ℝ)*gap t d := by
  have m : ∃ i j : ℕ, 0 < i ∧ 0 < j ∧
      t = 103768467013*i + 10439860591*j ∧ d = 65470613321*i + 6586818670*j := by
    apply cone (r:=0) (H:=H) (by simpa using g) (by simpa using q) (by omega)
    · unfold H
      push_cast
      linarith only [basis_cost.2.1]
    unfold H
    push_cast
    linarith only [basis_cost.2.2.1]
  obtain ⟨i,j,hi,hj,v,b⟩ := m
  obtain ⟨f,z⟩ := cost_box v b
  unfold H at g ⊢
  push_cast at g ⊢
  have l : (10890332518:ℝ)*i ≤ 23902553859*j := by linarith only [g,z]
  have m : 10890332518*i ≤ 23902553859*j := by exact_mod_cast l
  have s := index_limit w a v b m
  have u : (i:ℝ) ≤ 2*j := by exact_mod_cast s
  have r : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  refine ⟨by rw [b]; positivity,size_limit w a v b,?_⟩
  linarith only [u,r,f]

theorem path_lower (h : High H x k) (p : 0 < k) (w : k < deadline)
    (a : counts k x = (t,d)) (g : 0 ≤ gap t d) (v : x ≤ orbit step k x) :
    0 < d ∧ d ≤ 10^12 ∧
      6365666400 ≤ 3*(H:ℝ)*(log (orbit step k x) - log x + gap t d) := by
  have hp : 0 < H := by decide
  have l := log_le_log (x:=(x:ℝ)) (y:=(orbit step k x:ℝ))
    (by exact_mod_cast hp.trans_le h.start) (by exact_mod_cast v)
  have r := mul_le_mul_of_nonneg_left
    (show gap t d ≤ log (orbit step k x) - log x + gap t d by linarith only [l])
    (Nat.cast_nonneg (α:=ℝ) H)
  have c := (h.cost hp a).2
  obtain ⟨b,z,f⟩ := lattice_lower p w (duration a) (mul_nonneg (Nat.cast_nonneg _) g) (r.trans c)
  exact ⟨b,z,by linarith only [f,r]⟩

theorem return_gap (h : High H x k) (a : counts k x = (t,d)) (e : orbit step k x = x) :
    0 ≤ gap t d := by
  have c := (h.cost (by decide) a).1
  rw [e,sub_self,zero_add] at c
  exact nonneg_of_mul_nonneg_right c (by unfold H; positivity : (0:ℝ) < H)

theorem mass_charge {y : ℕ} (p : H ≤ y) : 3*(H:ℝ)*charge y ≤ mass y := by
  have z := (by decide : 10000 ≤ H).trans p
  have v : (0:ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  rw [mass,le_div_iff₀ v]
  linarith only [mul_le_mul_of_nonneg_left (charge_bounds z).2.2 (Nat.cast_nonneg (α:=ℝ) H)]

end
end ConjectureLab.Collatz.Returns.Seven
