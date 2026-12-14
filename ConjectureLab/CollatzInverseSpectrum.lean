module

public import ConjectureLab.CollatzInverseOrigins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# All positive subsequential limits off the periodic points

At any fixed positive threshold, only finitely many escaping
components can contribute. Every nonzero accumulation value comes
from one of their forward limits.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace InverseMass
open Finset

noncomputable section

open Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

variable {a b : ℝ} {Y : ℕ → ℕ}

/-- Limits are taken along integers tending to infinity, with
periodic points excluded but their nonperiodic ancestors allowed. -/
def Cluster (a : ℝ) : Prop :=
  ∃ Y : ℕ → ℕ, Tendsto Y atTop atTop ∧
    (∀ i, ¬3 ∣ Y i ∧ Y i ∉ Periods.periodicPoints) ∧
    Tendsto (fun i => ratio (Y i)) atTop (nhds a)

theorem tendsto_height (inj : InjectiveOrbit n) :
    Tendsto (fun t => orbit shortcut t n) atTop atTop := by
  exact tendsto_atTop.2 fun B => eventually_atTop.mpr
    ((injectiveOrbit_iff_escape n).mp inj B)

theorem cluster_of_escape (unit : ¬3 ∣ n) (inj : InjectiveOrbit n) :
    Cluster (limit n) :=
  ⟨_,tendsto_height inj,fun i => ⟨unit_orbit unit i,off_cycle (inj.tail i)⟩,
    ratio_tends unit inj⟩

theorem transfer_often (high : Tendsto Y atTop atTop)
    (hits : ∃ᶠ i in atTop, ∃ t, orbit shortcut t x = Y i)
    {P : ℕ → Prop} (event : ∀ᶠ t in atTop, P (orbit shortcut t x)) :
    ∃ᶠ i in atTop, P (Y i) := by
  obtain ⟨i,h⟩ := eventually_atTop.1 event
  obtain ⟨B,b⟩ := late_time x i
  apply (hits.and_eventually (high.eventually (eventually_ge_atTop B))).mono
  rintro j ⟨⟨t,e⟩,l⟩
  exact e ▸ h t (b _ l _ e)

theorem limit_unique (high : Tendsto Y atTop atTop)
    (hits : ∃ᶠ i in atTop, ∃ t, orbit shortcut t x = Y i)
    (hy : Tendsto (fun i => ratio (Y i)) atTop (nhds a))
    (hx : Tendsto (fun t => ratio (orbit shortcut t x)) atTop (nhds b)) : a = b := by
  rcases lt_trichotomy a b with l|e|l
  · obtain ⟨c,v,w⟩ := exists_between l
    have f := transfer_often (P := fun z => c < ratio z) high hits (hx.eventually (lt_mem_nhds w))
    obtain ⟨i,p,q⟩ := (f.and_eventually (hy.eventually (gt_mem_nhds v))).exists
    exact (lt_asymm p q).elim
  · exact e
  · obtain ⟨c,v,w⟩ := exists_between l
    have f := transfer_often (P := fun z => ratio z < c) high hits (hx.eventually (gt_mem_nhds v))
    obtain ⟨i,p,q⟩ := (f.and_eventually (hy.eventually (lt_mem_nhds w))).exists
    exact (lt_asymm p q).elim

theorem Cluster.locate (c : Cluster a) (l : 2600*(243/256:ℝ)^k < a) :
    ∃ x ∈ range (2*32^k), ¬3 ∣ x ∧ InjectiveOrbit x ∧ a = limit x := by
  obtain ⟨Y,high,q,h⟩ := c
  obtain ⟨B,b⟩ := large_sources k
  have f : ∀ᶠ i in atTop, ∃ x ∈ range (2*32^k), ¬3 ∣ x ∧ InjectiveOrbit x ∧
      ∃ t, orbit shortcut t x = Y i := by
    apply ((high.eventually (eventually_ge_atTop B)).and (h.eventually (lt_mem_nhds l))).mono
    exact fun i hi => b _ hi.1 (q i).1 (q i).2 hi.2
  obtain ⟨x,v,z⟩ := (frequently_exists_finset _).mp f.frequently
  obtain ⟨_,ux,inj,_⟩ := z.exists
  exact ⟨x,v,ux,inj,limit_unique high (z.mono fun _ r => r.2.2) h (ratio_tends ux inj)⟩

theorem cluster_iff (pos : 0 < a) :
    Cluster a ↔ ∃ x, ¬3 ∣ x ∧ InjectiveOrbit x ∧ a = limit x := by
  constructor
  · intro c
    obtain ⟨_,l⟩ := choose_floor pos
    obtain ⟨x,_,h⟩ := c.locate l
    exact ⟨x,h⟩
  · rintro ⟨x,u,h,rfl⟩
    exact cluster_of_escape u h

theorem finite_above (pos : 0 < b) : {a | b ≤ a ∧ Cluster a}.Finite := by
  obtain ⟨k,l⟩ := choose_floor pos
  refine ((range (2*32^k)).finite_toSet.image limit).subset ?_
  rintro a ⟨ge,c⟩
  obtain ⟨x,h,_,_,e⟩ := c.locate (l.trans_le ge)
  exact ⟨x,h,e.symm⟩

end
end InverseMass
end ConjectureLab.Collatz
