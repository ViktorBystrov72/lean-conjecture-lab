module

public import ConjectureLab.CollatzHeightBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic correction on any high segment

A final partial block costs at most its number of odd inputs. The
estimates also apply to segments that repeat a vertex.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

open Finset Real Periods

variable {x H M k t d r : ℕ}

theorem High.estimate (h : High H x k) (p : 2^71 ≤ H) (c : counts k x = (t,d))
    (v : OddCap M x k) :
    let E := log (orbit step k x) - log x + gap t d
    3*H*E ≤ 7222/10000*d + 185 ∧ 144/100*((d:ℝ)-665) ≤ 3*M*E := by
  dsimp only
  induction d using Nat.strong_induction_on generalizing x t k with
  | ind d ih =>
    by_cases l : d < 665
    · obtain ⟨a,b⟩ := h.cost (by omega) c
      have q : (d:ℝ) ≤ 665 := by exact_mod_cast l.le
      have e := nonneg_of_mul_nonneg_right a
        (show (0:ℝ) < H by exact_mod_cast (by omega : 0 < H))
      constructor
      · linarith only [b,q]
      linarith only [q,mul_nonneg (Nat.cast_nonneg M) e]
    have m : 665 ≤ d := by omega
    obtain ⟨j,b,s,u,rfl,a,w⟩ := cut c m
    have f : High H x j := fun i l => h i (by omega)
    have g : OddCap M x j := fun i l => v i (by omega)
    obtain ⟨f₁,f₂⟩ := f.block p a g
    have z := Nat.add_sub_of_le b
    obtain ⟨g₁,g₂⟩ := ih (d-665) (by omega) (h.part z.le) w (v.part z.le)
    have endpt : orbit step (k-j) (orbit step j x) = orbit step k x := by rw [← travel,z]
    rw [endpt] at g₁ g₂
    unfold gap at *
    rw [Nat.cast_sub m] at g₁ g₂
    push_cast at f₁ f₂ g₁ g₂ ⊢
    constructor
    · linarith only [f₁,g₁]
    linarith only [f₂,g₂]

theorem High.upper (h : High H x k) (p : 2^71 ≤ H) (c : counts k x = (t,d)) :
    3*H*(log (orbit step k x) - log x + gap t d) ≤ 7222/10000*d + 185 := by
  let M := (range k).sup (fun i => orbit step i x)
  have v : OddCap M x k := fun i l _ =>
    le_sup (f:=fun i => orbit step i x) (mem_range.mpr l)
  exact (h.estimate p c v).1

theorem High.return_upper (h : High H x k) (p : 2^71 ≤ H) (c : counts k x = (t,d))
    (e : orbit step k x = x) : 3*H*gap t d ≤ 7222/10000*d + 185 := by
  simpa only [e,sub_self,zero_add] using h.upper p c

theorem High.return_lower (h : High H x k) (p : 2^71 ≤ H) (c : counts k x = (t,d))
    (v : OddCap M x k) (e : orbit step k x = x) :
    144/100*((d:ℝ)-665) ≤ 3*M*gap t d := by
  simpa only [e,sub_self,zero_add] using (h.estimate p c v).2

theorem High.near_upper (h : High H x k) (p : 2^71 ≤ H) (c : counts k x = (t,d))
    (e : x ≤ orbit step k x + r) : 3*H*gap t d ≤ 3*r + 7222/10000*d + 185 := by
  have b := log_change (by omega : 0 < H) (h k le_rfl) h.start r e
  linarith only [b,h.upper p c]

end ConjectureLab.Collatz.Returns
