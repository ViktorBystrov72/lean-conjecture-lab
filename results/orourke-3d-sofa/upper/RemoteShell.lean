import RemoteExterior
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Piecewise

/-!
# The boundary itself is a connected representative of volume zero

A separation of the boundary would give a circle-valued function
whose lift changes by one along an exterior connection but stays
constant in the body. No local connectedness of the body is used.
-/

namespace OrourkeSofa.Remote.Shell

open Set Topology MeasureTheory Saturation PoseClass
noncomputable section

variable {B : Set P} {x y : P}

theorem crossing (c : IsClosed B) (k : IsPreconnected B)
    (hx : x ∈ frontier B) (hy : y ∈ frontier B)
    {S : Set P} (s : IsPreconnected S) (i : S ⊆ (interior B)ᶜ) (u : x ∈ S) (v : y ∈ S)
    {f : C(P,ℝ)} (a : f x = 0) (b : f y = 1)
    (boundary : ∀ p ∈ frontier B, f p = 0 ∨ f p = 1) : False := by
  classical
  let q := fun t : ℝ => (t : AddCircle (1:ℝ))
  have cov : IsCoveringMap q := AddCircle.isCoveringMap_coe _
  have agree (p : P) (h : p ∈ frontier B) : q 0 = q (f p) := by
    rcases boundary p h with e|e
    · rw [e]
    · rw [e]
      exact (AddCircle.coe_period (1:ℝ)).symm
  let g : C(P,AddCircle (1:ℝ)) :=
    ⟨B.piecewise (fun _ => q 0) (q ∘ f),
      Continuous.piecewise agree continuous_const (cov.continuous.comp f.continuous)⟩
  have inside (p : P) (h : p ∈ B) : g p = q 0 := piecewise_eq_of_mem B (fun _ => q 0) (q ∘ f) h
  have outside (p : P) (h : p ∈ S) : g p = q (f p) := by
    by_cases e : p ∈ B
    · exact (inside _ e).trans (agree p ⟨subset_closure e,i h⟩)
    · exact piecewise_eq_of_notMem B (fun _ => q 0) (q ∘ f) e
  have j : frontier B ⊆ B := frontier_subset_closure.trans_eq c.closure_eq
  obtain ⟨F,⟨e,l⟩,_⟩ := cov.existsUnique_continuousMap_lifts g x 0 (inside x (j hx)).symm
  have eq (p : P) : q (F p) = g p := congrFun l p
  have z : F y = 0 :=
    cov.eqOn_of_comp_eqOn k F.continuous.continuousOn continuousOn_const
      (fun p h => (eq p).trans (inside p h)) (j hx) e (j hy)
  have w : F y = f y :=
    cov.eqOn_of_comp_eqOn s F.continuous.continuousOn f.continuous.continuousOn
      (fun p h => (eq p).trans (outside p h)) u (e.trans a.symm) v
  exact zero_ne_one (z.symm.trans (w.trans b))

theorem connected (s : saturated B) (c : IsCompact B) (k : IsConnected B) :
    IsConnected (frontier B) := by
  refine ⟨Exterior.nonempty c k,isPreconnected_closed_iff.mpr ?_⟩
  rintro U V a b cover ⟨x,hx,i⟩ ⟨y,hy,j⟩
  by_contra bad
  have d : Disjoint (frontier B ∩ U) (frontier B ∩ V) :=
    disjoint_left.mpr fun p e h => bad ⟨p,e.1,e.2,h.2⟩
  obtain ⟨f,z,w,_⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_frontier.inter a) (isClosed_frontier.inter b) d
  obtain ⟨S,t,q,u,v⟩ := Exterior.exterior s c k hx hy
  exact crossing c.isClosed k.2 hx hy t q u v (f:=f) (z ⟨hx,i⟩) (w ⟨hy,j⟩)
    (fun p hp => (cover hp).imp (fun e => z ⟨hp,e⟩) (fun e => w ⟨hp,e⟩))

theorem compact (c : IsCompact B) : IsCompact (frontier B) :=
  c.of_isClosed_subset isClosed_frontier (frontier_subset_closure.trans_eq c.isClosed.closure_eq)

theorem representative (s : saturated B) (c : IsCompact B) (k : IsConnected B) :
    IsCompact (frontier B) ∧ IsConnected (frontier B) ∧ volume (frontier B) = 0 ∧
      same B (frontier B) :=
  ⟨compact c,connected s c k,Saturation.boundary s c k,
    boundary_controls c (Subset.refl _) (frontier_subset_closure.trans_eq c.isClosed.closure_eq)⟩

theorem ordinary (c : IsCompact B) (k : IsConnected B) {M : ℝ} (hm : 0 < M)
    (p : travels M B) (e : vol B = Margins.valueAt M) :
    IsCompact (frontier B) ∧ IsConnected (frontier B) ∧ volume (frontier B) = 0 ∧
      same B (frontier B) := representative (Saturation.ordinary hm p e) c k

theorem relaxed (c : IsCompact B) (k : IsConnected B) {M : ℝ} (hm : 0 < M)
    (p : Limit.physicalContinuum M B) (e : vol B = LeftLimit.relaxedAt M) :
    IsCompact (frontier B) ∧ IsConnected (frontier B) ∧ volume (frontier B) = 0 ∧
      same B (frontier B) := representative (Saturation.relaxed hm p e) c k

#print axioms crossing
#print axioms connected
#print axioms compact
#print axioms representative
#print axioms ordinary
#print axioms relaxed

end
end OrourkeSofa.Remote.Shell
