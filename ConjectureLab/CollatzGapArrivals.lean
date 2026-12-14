module

public import ConjectureLab.CollatzGapDisjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Long disjoint prefixes in every sufficiently late first-visit layer
-/

@[expose] public section
namespace ConjectureLab.Collatz.LongGap

open Partners Filter

noncomputable section

open Delays

variable {d j L i s x h g : ℕ}

/-- After fixing a prefix, the terminal odd count and the ordinary
first-visit time can be prescribed independently in the indicated ranges. -/
theorem prescribe (u : x < 2^s) (p : Fusion.Run s x 1) (l : i ≤ s)
    (e : oddSteps i x ≠ oddSteps i (x+1)) (v : oddSteps s x < d) :
    ∀ᶠ D : ℕ in atTop, Late d i D := by
  let m := d-oddSteps s x-1
  let B := s+oddSteps s x+3+Frontier.period (oddSteps s x+0)+7*m
  filter_upwards [eventually_ge_atTop B,eventually_ge_atTop (s+d+1)] with D b r
  obtain ⟨t,c,a,f,S,y,_,q⟩ := Census.common_clocks u p (n:=0) (m:=m) b 0
  have z : c=d := by unfold m at f; omega
  rw [z] at a q
  obtain ⟨X,hX⟩ := Finset.card_pos.mp (y.symm ▸ Nat.two_pow_pos m : 0 < S.card)
  obtain ⟨w,k⟩ := q X hX
  have b : X ≡ x [MOD 2^s] := by simpa using w
  have o := separated_congr e l b
  have h : Clock X t d := k 0 (by decide)
  have g : Clock (X+1) t d := k 1 le_rfl
  exact ⟨X,t,a,by omega,h,g,fun _ f _ c => disjoint h g (by omega) o f c⟩

theorem RepeatGap.arrivals (w : RepeatGap L h g) (b : 515*h+7+j ≤ d) :
    ∀ᶠ D : ℕ in atTop, Late d (L*j) D := by
  obtain ⟨t,a,f,p⟩ := w.seed
  obtain ⟨x,u,q,r,e⟩ := complete w (w.iterate p j)
  have y := prescribe u q (Nat.le_add_right _ _) e (by omega : _ < d)
  exact y.mono (fun _ c => c.down (Nat.le_add_left _ _))

/-- In each sufficiently late ordinary layer there are neighbours
with exactly d odd inputs each whose first L j shortcut steps have
disjoint state sets, including the endpoints. -/
theorem late (l : 2 ≤ L) (v : 517*2^L+j ≤ d) :
    ∀ᶠ D : ℕ in atTop, Late d (L*j) D := by
  obtain ⟨h,b,g,w⟩ := exists_gap l
  have f := Nat.pow_le_pow_right (by decide : 0 < 2) l
  exact w.arrivals (by omega)

/-- For fixed M, first take d large, then the ordinary time D large
depending on d. Both shortcut counts equal D-d. -/
theorem late_log (M : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ᶠ D : ℕ in atTop, Late d (M*Nat.log 2 d*d/(M+1)) D := by
  filter_upwards [parameters M] with d e
  obtain ⟨L,j,l,v,w⟩ := e
  exact (late l v).mono (fun _ p => p.down w)

end
end ConjectureLab.Collatz.LongGap
