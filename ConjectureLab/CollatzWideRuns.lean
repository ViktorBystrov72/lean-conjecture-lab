module

public import ConjectureLab.CollatzFusionTable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Wide witnesses in consecutive runs

Once a positive start reaches one, the times s at which a full
interval of witnesses exists have bounded gaps. Neither the length
of the interval nor the prescribed trailing digits affect the gap
bound. Both can affect the starting threshold.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Fusion
open Finset

noncomputable section

open Partners Savings

open Positions Frontier

variable {r c n d m D k b s : ℕ}

/-- The square bracket [s,s+J] concerns the clock parameter in 4s.
For an individual interval its width may depend on the table. -/
theorem table_windows (m : ℕ) :
    ∃ J : ℕ, ∀ n : ℕ, 0 < n → ReachesOne step n → ∃ A : ℕ,
      ∀ s ≥ A, ∃ u i, s ≤ u ∧ u ≤ s+J ∧
        ∀ r D b, A+210*widthBits r D b ≤ 4*s →
          ∃ X, Table n (4*u) (widthBits r D b) X r D b ∧
            ∀ y, y/2^widthBits r D b=X → y/2^i=m ∧ 2^u*n ≤ y := by
  obtain ⟨J,g⟩ := wide_windows m
  refine ⟨J,fun n pn reach => ?_⟩
  obtain ⟨A,G⟩ := g n pn reach
  refine ⟨A,fun s l => ?_⟩
  obtain ⟨u,i,h,p,f⟩ := G s l
  refine ⟨u,i,h,p,fun r D b room => ?_⟩
  obtain ⟨X,F,head⟩ := f room (by decide : 0 < 1)
    ((one_iff (depth r D) _).mpr le_rfl)
    (le_refl (widthBits r D b) : depth r D+period (depth r D)+4*depth r D+6*b ≤ _)
  have w : depth r D ≤ widthBits r D b := by unfold widthBits; omega
  exact ⟨X,to_table F w (by omega),head⟩

/-- Every point of the interval is itself a wide witness for n
at the same depth, with the same leading block at the same index.
Only the first point has its low digits prescribed. -/
def WideRun (n m r c D s : ℕ) :=
  ∃ y i, y%2^r=c ∧ ∀ j ≤ D, Routing.Wide s n (y+j) ∧ (y+j)/2^i=m

theorem WideRun.reaches (pn : 0 < n) (p : 0 < s) (w : WideRun n m r c D s) :
    ReachesOne step n := by
  obtain ⟨y,i,_,f⟩ := w
  exact (f 0 (Nat.zero_le _)).1.reaches pn p

/-- No dependence of J on n, D, r or c. -/
theorem wide_run_windows (m : ℕ) :
    ∃ J : ℕ, ∀ n : ℕ, 0 < n → ReachesOne step n → ∀ r D : ℕ, ∃ S : ℕ,
      ∀ s ≥ S, ∃ u, s ≤ u ∧ u ≤ s+J ∧ ∀ c < 2^r, WideRun n m r c D u := by
  obtain ⟨J,F⟩ := table_windows m
  refine ⟨J,fun n pn reach r D => ?_⟩
  obtain ⟨A,h⟩ := F n pn reach
  refine ⟨A+210*widthBits r D 0,fun s l => ?_⟩
  obtain ⟨u,i,p,q,g⟩ := h s (by omega)
  obtain ⟨X,f,top⟩ := g r D 0 (by omega)
  refine ⟨u,p,q,fun c hc => ?_⟩
  obtain ⟨S,sz,t⟩ := f _ hc
  obtain ⟨y,hy⟩ := card_pos.mp (sz.symm ▸ Nat.two_pow_pos 0)
  obtain ⟨e,a⟩ := t _ hy
  refine ⟨y,i,e,fun j hj => ?_⟩
  obtain ⟨v,z⟩ := a j hj
  obtain ⟨head,high⟩ := top _ v
  exact ⟨⟨z.symm,high⟩,head⟩

theorem wide_run_iff (pn : 0 < n) (m D : ℕ) (hc : c < 2^r) :
    ReachesOne step n ↔ ∃ s, 0 < s ∧ WideRun n m r c D s := by
  constructor
  · intro a
    obtain ⟨_,g⟩ := wide_run_windows m
    obtain ⟨S,h⟩ := g n pn a r D
    obtain ⟨u,p,_,f⟩ := h (S+1) (by omega)
    exact ⟨_,by omega,f c hc⟩
  · rintro ⟨s,p,w⟩
    exact w.reaches pn p

end
end Fusion
end ConjectureLab.Collatz
