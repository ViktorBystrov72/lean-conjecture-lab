import RemoteRationalCells
import RemoteFrontier

/-!
# A computable integer coefficient for every positive rational gap

One unlabelled graph suffices, with a four-site test at each center
and separate endpoint tests. Its largest successful selection bounds
the relaxed maximum from above. The same selection gives an ordinary
motion of an explicit smaller volume at the shifted gap.
-/

namespace OrourkeSofa.Remote.GapCount

open Set Relation FiniteSearch RemoteGraph RationalCells SignedCells Limit Distant LeftLimit

variable {n : ℕ} (M : ℚ) (S : Finset (Index n))

abbrev Vertex := {j : Facet n // RationalCells.admissible S M j}

def edge (a b : Vertex M S) := SignedCells.meet a.val b.val

instance : DecidableRel (edge M S) := fun _ _ => by unfold edge; infer_instance

def success := Discrete.connected S ∧ ∃ a b : Vertex M S, SignedCells.initial a.val ∧
  strip S a.val 1 ∧ strip S a.val 2 ∧ strip S b.val 0 ∧ strip S b.val 1 ∧
  reachable (edge M S) a b

instance : Decidable (success M S) := by unfold success; infer_instance

def choices (M : ℚ) (n : ℕ) := Finset.univ.filter (success M (n:=n))
def number (M : ℚ) (n : ℕ) := (choices M n).sup Finset.card
def estimate (M : ℚ) (n : ℕ) : ℚ := 8*((number M n:ℚ)/(n:ℚ)^3)

noncomputable section

variable {M : ℚ} (hn : 0 < n) (hm : 0 < (M:ℝ))

abbrev Geom (M : ℚ) := AnyGrid.Nodes (material hn) (orientations hn) (S : Set (Index n)) M

def toGeom (a : Vertex M S) : Geom S hn M := ⟨a.val,(room_iff S hn hm a.val).mp a.property⟩
def toVertex (a : Geom S hn M) : Vertex M S := ⟨a.val,(room_iff S hn hm a.val).mpr a.property⟩

include hm

theorem forward {a b : Vertex M S} (walk : reachable (edge M S) a b) :
    ReflTransGen (Meets (fun x : Geom S hn M => Padded.cell (orientations hn) x.val))
      (toGeom S hn hm a) (toGeom S hn hm b) := by
  exact ReflTransGen.lift (r:=edge M S)
    (p:=Meets (fun x : Geom S hn M => Padded.cell (orientations hn) x.val)) (toGeom S hn hm)
    (fun x y e => (meet_iff hn x.val y.val).mp e) a b ((reachable_iff _).mp walk)

theorem backward {a b : Geom S hn M}
    (walk : ReflTransGen (Meets (fun x : Geom S hn M => Padded.cell (orientations hn) x.val)) a b) :
    reachable (edge M S) (toVertex S hn hm a) (toVertex S hn hm b) := by
  exact (reachable_iff _).mpr (ReflTransGen.lift (p:=edge M S)
    (r:=Meets (fun x : Geom S hn M => Padded.cell (orientations hn) x.val)) (toVertex S hn hm)
    (fun x y e => (meet_iff hn x.val y.val).mpr e) a b walk)

theorem exact_test : success M S ↔
    AnyGrid.accepted (material hn) (orientations hn) M (S : Set (Index n)) := by
  constructor
  · rintro ⟨k,a,b,e,i,j,l,u,w⟩
    exact ⟨(Discrete.linked_iff hn S).mp k,toGeom S hn hm a,toGeom S hn hm b,
      (initial_iff hn _).mp e,(start_iff S hn _).mp ⟨i,j⟩,
      (end_iff S hn M _).mp ⟨l,u⟩,forward S hn hm w⟩
  · rintro ⟨k,a,b,e,f,g,w⟩
    obtain ⟨i,j⟩ := (start_iff S hn _).mpr f
    obtain ⟨l,u⟩ := (end_iff S hn M _).mpr g
    exact ⟨(Discrete.linked_iff hn S).mpr k,toVertex S hn hm a,toVertex S hn hm b,
      (initial_iff hn _).mpr e,i,j,l,u,backward S hn hm w⟩

include hn

theorem cover : ∃ T ∈ choices M n, relaxedAt M ≤ 8*((T.card:ℝ)/(n:ℝ)^3) := by
  classical
  obtain ⟨C,i,c,k,pass,eq⟩ := UniversalBox.normalize hm (LeftLimit.maximum hm).1.1
  let A := (material hn).occupied C
  let F := A.toFinite
  have ok : success M F.toFinset := by
    rw [exact_test _ hn hm,F.coe_toFinset]
    exact AnyGrid.encode _ _ hm i k pass
  refine ⟨F.toFinset,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok⟩,?_⟩
  rw [← eq,← A.ncard_eq_toFinset_card F,← cover_vol hn]
  exact mul_le_mul_of_nonneg_left (Grow.mono ((material hn).body_covered i)
    ((material hn).raw_compact A)) (by norm_num)

theorem upper : relaxedAt M ≤ (estimate M n : ℝ) := by
  obtain ⟨T,h,e⟩ := cover hn hm
  have b : T.card ≤ number M n := Finset.le_sup (f:=Finset.card) h
  unfold estimate
  push_cast
  exact e.trans (by gcongr)

theorem largest : ∃ T, success M (n:=n) T ∧ number M n = T.card := by
  obtain ⟨T,h,_⟩ := cover hn hm
  obtain ⟨U,hu,e⟩ := Finset.exists_mem_eq_sup _ ⟨T,h⟩ Finset.card
  exact ⟨U,(Finset.mem_filter.mp hu).2,e⟩

theorem lower (h : 0 < Padded.gap M n) :
    (Padded.width n)⁻¹ ^ 3 * (estimate M n : ℝ) ∈ physicalVolumes (Padded.gap M n) := by
  obtain ⟨T,ok,eq⟩ := largest hn hm
  have hit := (exact_test T hn hm).mp ok
  have pos : 0 < Padded.width n := zero_lt_one.trans (Padded.cost hn).2
  have k := (material hn).raw_compact (T : Set (Index n))
  have c := ((material hn).raw_path hit.1).isConnected
  have e : (Padded.width n)⁻¹*((M:ℝ)+1) = Padded.gap M n+1 := by
    rw [Padded.gap,sub_add_cancel,div_eq_inv_mul]
  have pass := AnyGrid.decode _ _ (inv_pos.mpr pos) h (inv_mul_cancel₀ pos.ne') e hit
  refine ⟨_,copy_compact (copy_compact k _) _,copy_connected (copy_connected c _) _,pass,?_⟩
  rw [copy_volume (copy_compact k _) (inv_pos.mpr pos),copy_volume k (show (0:ℝ) < 2 by norm_num),
    cover_vol hn,ncard_coe_finset,estimate,eq]
  push_cast
  ring

omit hm in
theorem cap (M : ℚ) : (estimate M n : ℝ) ≤ 48 := by
  have ub : number M n ≤ 6*n^3 := by
    apply Finset.sup_le
    intro T _
    rw [← index_card,Nat.card_eq_fintype_card]
    exact T.card_le_univ
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  have le : (number M n:ℝ) ≤ 6*(n:ℝ)^3 := by exact_mod_cast ub
  unfold estimate
  push_cast
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

#print axioms forward
#print axioms backward
#print axioms exact_test
#print axioms cover
#print axioms upper
#print axioms largest
#print axioms lower
#print axioms cap

end
end OrourkeSofa.Remote.GapCount
