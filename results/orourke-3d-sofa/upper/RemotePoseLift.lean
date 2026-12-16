import ConjectureLab.Orourke.Distant

/-!
# Lifting rotation arcs with one fixed row

Press each pose against the outer x and z walls. Its allowed y
translations form an interval. The upper endpoint is continuous
on each fixed-x-row set, and the lower one on each fixed-z-row set.
The two endpoint functions need not both be continuous.
-/

namespace OrourkeSofa.Remote.PoseLift

open Matrix Set Translation
noncomputable section

variable {B : Set P} {R S T : Mat} {M y : ℝ} {a b : P}

def feasible (M : ℝ) (B : Set P) : Set Mat :=
  {R | ∃ a, (R,a) ∈ legal M B}

def row (D : Set Mat) (i : Fin 3) (R : Mat) : Set Mat :=
  {S | S ∈ D ∧ ∀ p : P, (S *ᵥ p) i = (R *ᵥ p) i}

def linked (M : ℝ) (B : Set P) (R S : Mat) : Prop :=
  ∀ a b, (R,a) ∈ legal M B → (S,b) ∈ legal M B → JoinedIn (legal M B) (R,a) (S,b)

def dx (B : Set P) (R : Mat) := 1-sSup ((fun p => (R *ᵥ p) 0) '' B)
def dz (B : Set P) (R : Mat) := -sInf ((fun p => (R *ᵥ p) 2) '' B)
def place (B : Set P) (R : Mat) (y : ℝ) : MatrixPose := (R,![dx B R,y,dz B R])

theorem comp_cont (i : Fin 3) : Continuous (fun u : Mat × P => (u.1 *ᵥ u.2) i) :=
  (continuous_apply i).comp (continuous_fst.matrix_mulVec continuous_snd)

theorem place_cont (hc : IsCompact B) {f : Mat → ℝ} (hf : Continuous f) :
    Continuous (fun R => place B R (f R)) := by
  refine continuous_id.prodMk (continuous_pi ?_)
  intro i
  fin_cases i
  · exact continuous_const.sub (hc.continuous_sSup (f:=fun R p => (R *ᵥ p) 0) (comp_cont 0))
  · exact hf
  · exact (hc.continuous_sInf (f:=fun R p => (R *ᵥ p) 2) (comp_cont 2)).neg

theorem bounds (hm : 0 < M) (hc : IsCompact B) (hb : B.Nonempty)
    (h : (R,a) ∈ legal M B) :
    a 0 ≤ dx B R ∧ dz B R ≤ a 2 ∧
    ∀ p ∈ B, (R *ᵥ p) 0+dx B R ≤ 1 ∧ 0 ≤ (R *ᵥ p) 2+dz B R := by
  have c (i : Fin 3) : IsCompact ((fun p => (R *ᵥ p) i) '' B) :=
    hc.image ((continuous_apply i).comp (rot_continuous R))
  obtain ⟨p,hp,ep⟩ := (c 0).sSup_mem (hb.image _)
  obtain ⟨q,hq,eq⟩ := (c 2).sInf_mem (hb.image _)
  have x : (R *ᵥ p) 0+a 0 ≤ 1 := ((corridor_iff_pos hm _).mp (h.2 p hp)).1
  have z : 0 ≤ (R *ᵥ q) 2+a 2 := ((corridor_iff_pos hm _).mp (h.2 q hq)).2.2.2.1
  unfold dx dz
  refine ⟨by linarith,by linarith,fun r hr => ?_⟩
  exact ⟨by linarith [le_csSup (c 0).bddAbove (mem_image_of_mem _ hr)],
    by linarith [csInf_le (c 2).bddBelow (mem_image_of_mem _ hr)]⟩

theorem between {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) {x y : ℝ} (h : x ≤ y) :
    (1-s)*x+s*y ∈ Icc x y := by
  constructor
  · linarith only [mul_nonneg hs.1 (sub_nonneg.mpr h)]
  · linarith only [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr h)]

theorem press_path (hm : 0 < M) (hc : IsCompact B) (hb : B.Nonempty)
    (h : (R,a) ∈ legal M B) :
    JoinedIn (legal M B) (R,a) (place B R (a 1)) := by
  let f : ℝ → MatrixPose := fun s => (R, ![(1-s)*a 0+s*dx B R,a 1,(1-s)*a 2+s*dz B R])
  have c : Continuous f := by
    refine continuous_const.prodMk (continuous_pi ?_)
    intro i
    fin_cases i <;> simp <;> fun_prop
  have e : f 0 = (R,a) := by
    refine Prod.ext rfl ?_
    funext i
    fin_cases i <;> simp [f]
  refine JoinedIn.ofLine c.continuousOn e (by simp [f,place]) ?_
  obtain ⟨x,z,b⟩ := bounds hm hc hb h
  rintro _ ⟨s,hs,rfl⟩
  refine ⟨h.1,fun p hp => (corridor_iff_pos hm _).mpr ?_⟩
  change Fits M ((R *ᵥ p) 0+((1-s)*a 0+s*dx B R)) ((R *ᵥ p) 1+a 1)
    ((R *ᵥ p) 2+((1-s)*a 2+s*dz B R))
  have X := between hs x
  have Z : (1-s)*a 2+s*dz B R ∈ Icc (dz B R) (a 2) := by
    have k := between (s:=1-s) (by constructor <;> linarith [hs.1,hs.2]) z
    convert k using 1
    ring
  apply press _ _ _ _ _ _ ((corridor_iff_pos hm _).mp (h.2 p hp))
  · exact add_le_add le_rfl X.1
  · exact (add_le_add le_rfl X.2).trans (b p hp).1
  · exact add_le_add le_rfl Z.2
  · exact (b p hp).2.trans (add_le_add le_rfl Z.1)

theorem heights {M x z u v y : ℝ} (a : Fits M x u z) (b : Fits M x v z)
    (h : y ∈ Icc u v) : Fits M x y z := by
  obtain ⟨c,d,_,e,_,l⟩ := a
  obtain ⟨_,_,f,_,r,_⟩ := b
  exact ⟨c,d.trans h.1,h.2.trans f,e,r.imp_right h.2.trans,l.imp_left (fun v => v.trans h.1)⟩

theorem vertical (hm : 0 < M) {s t : ℝ}
    (h : place B R s ∈ legal M B) (j : place B R t ∈ legal M B) :
    JoinedIn (legal M B) (place B R s) (place B R t) := by
  let f : ℝ → MatrixPose := fun u => place B R ((1-u)*s+u*t)
  have c : Continuous f := by
    refine continuous_const.prodMk (continuous_pi ?_)
    intro i
    fin_cases i <;> simp <;> fun_prop
  refine JoinedIn.ofLine c.continuousOn (by simp [f]) (by simp [f]) ?_
  rintro _ ⟨u,hu,rfl⟩
  refine ⟨h.1,fun p hp => (corridor_iff_pos hm _).mpr ?_⟩
  have a := (corridor_iff_pos hm _).mp (h.2 p hp)
  have b := (corridor_iff_pos hm _).mp (j.2 p hp)
  rcases le_total s t with e|e
  · exact heights a b (show (R *ᵥ p) 1+((1-u)*s+u*t) ∈ Icc ((R *ᵥ p) 1+s) ((R *ᵥ p) 1+t)
      from ⟨add_le_add le_rfl (between hu e).1,add_le_add le_rfl (between hu e).2⟩)
  · have w := between (s:=1-u) (by constructor <;> linarith [hu.1,hu.2]) e
    exact heights b a (show (R *ᵥ p) 1+((1-u)*s+u*t) ∈ Icc ((R *ᵥ p) 1+t) ((R *ᵥ p) 1+s)
      from ⟨by linarith [w.1],by linarith [w.2]⟩)

theorem same (hm : 0 < M) (hc : IsCompact B) (hb : B.Nonempty) (R : Mat) :
    linked M B R R := by
  intro a b ha h'
  have u := press_path hm hc hb ha
  have v := press_path hm hc hb h'
  exact u.trans ((vertical hm u.target_mem v.target_mem).trans v.symm)

theorem trans (h : linked M B R S) (j : linked M B S T) (hs : S ∈ feasible M B) :
    linked M B R T := by
  obtain ⟨b,hb⟩ := hs
  exact fun a c ha hc => (h a b ha hb).trans (j b c hb hc)

theorem symm (h : linked M B R S) : linked M B S R :=
  fun b a hb ha => (h a b ha hb).symm

/-- Pair each material point with the applicable wall height, taking
the closure only after attaching the height to that point. -/
def mask (B : Set P) (f : P → Prop) (u v : ℝ) : Set (P × ℝ) :=
  closure ((B ×ˢ {u}) ∪ ({p ∈ B | f p} ×ˢ {v}))

def caps (M : ℝ) (B : Set P) (R : Mat) : Set (P × ℝ) :=
  mask B (fun p => (R *ᵥ p) 0+dx B R < 0) (M+2) 1

def floors (M : ℝ) (B : Set P) (R : Mat) : Set (P × ℝ) :=
  mask B (fun p => 1 < (R *ᵥ p) 2+dz B R) 0 (M+1)

def offset (R : Mat) (z : P × ℝ) := z.2-(R *ᵥ z.1) 1
def topAt (M : ℝ) (B : Set P) (R S : Mat) := sInf (offset S '' caps M B R)
def baseAt (M : ℝ) (B : Set P) (R S : Mat) := sSup (offset S '' floors M B R)

theorem mask_compact (hc : IsCompact B) (f : P → Prop) (u v : ℝ) :
    IsCompact (mask B f u v) := by
  apply ((hc.prod (isCompact_singleton (x:=u))).union
    (hc.prod (isCompact_singleton (x:=v)))).closure_of_subset
  rintro z (a|a)
  · exact Or.inl a
  · exact Or.inr ⟨a.1.1,a.2⟩

theorem mask_nonempty (hb : B.Nonempty) (f : P → Prop) (u v : ℝ) :
    (mask B f u v).Nonempty := by
  obtain ⟨p,hp⟩ := hb
  exact ⟨(p,u),subset_closure (Or.inl ⟨hp,rfl⟩)⟩

theorem offset_cont : Continuous (fun z : Mat × P × ℝ => offset z.1 z.2) :=
  continuous_snd.snd.sub ((comp_cont 1).comp (continuous_fst.prodMk continuous_snd.fst))

theorem top_cont (hc : IsCompact B) (M : ℝ) (R : Mat) :
    Continuous (topAt M B R) :=
  (mask_compact hc _ _ _).continuous_sInf (f:=offset) offset_cont

theorem base_cont (hc : IsCompact B) (M : ℝ) (R : Mat) :
    Continuous (baseAt M B R) :=
  (mask_compact hc _ _ _).continuous_sSup (f:=offset) offset_cont

theorem test_mask {f : P → Prop} {u v : ℝ} {W : Set (P × ℝ)} (hw : IsClosed W) :
    mask B f u v ⊆ W ↔
      (∀ p ∈ B, (p,u) ∈ W) ∧ ∀ p ∈ B, f p → (p,v) ∈ W := by
  constructor
  · intro h
    exact ⟨fun _ hp => h (subset_closure (Or.inl ⟨hp,rfl⟩)),
      fun _ hp a => h (subset_closure (Or.inr ⟨⟨hp,a⟩,rfl⟩))⟩
  · rintro ⟨a,b⟩
    refine closure_minimal ?_ hw
    rintro ⟨p,t⟩ (⟨hp,ht⟩|⟨⟨hp,k⟩,ht⟩)
    · change t = u at ht
      exact ht.symm ▸ a p hp
    · change t = v at ht
      exact ht.symm ▸ b p hp k

theorem allowed (hm : 0 < M) (hc : IsCompact B) (hb : B.Nonempty)
    (h : R ∈ feasible M B) :
    place B R y ∈ legal M B ↔ baseAt M B R R ≤ y ∧ y ≤ topAt M B R R := by
  obtain ⟨a,ha⟩ := h
  have c : Continuous (offset R) :=
    offset_cont.comp (continuous_const.prodMk continuous_id)
  have l : baseAt M B R R ≤ y ↔
      (∀ p ∈ B, 0 ≤ (R *ᵥ p) 1+y) ∧
      ∀ p ∈ B, 1 < (R *ᵥ p) 2+dz B R → M+1 ≤ (R *ᵥ p) 1+y := by
    have hn : (floors M B R).Nonempty := mask_nonempty hb _ _ _
    have h₀ : IsCompact (floors M B R) := mask_compact hc _ _ _
    have e : baseAt M B R R ≤ y ↔ floors M B R ⊆ {z | offset R z ≤ y} := by
      refine ⟨fun h z hz => (le_csSup (h₀.image c).bddAbove (mem_image_of_mem _ hz)).trans h,
        fun h => csSup_le (hn.image _) ?_⟩
      rintro _ ⟨z,hz,rfl⟩
      exact h hz
    rw [e,floors,test_mask (isClosed_le c continuous_const)]
    simp only [mem_ofPred_eq,offset,sub_le_iff_le_add,add_comm y]
  have u : y ≤ topAt M B R R ↔
      (∀ p ∈ B, (R *ᵥ p) 1+y ≤ M+2) ∧
      ∀ p ∈ B, (R *ᵥ p) 0+dx B R < 0 → (R *ᵥ p) 1+y ≤ 1 := by
    have hn : (caps M B R).Nonempty := mask_nonempty hb _ _ _
    have h₀ : IsCompact (caps M B R) := mask_compact hc _ _ _
    have e : y ≤ topAt M B R R ↔ caps M B R ⊆ {z | y ≤ offset R z} := by
      refine ⟨fun h z hz => h.trans (csInf_le (h₀.image c).bddBelow (mem_image_of_mem _ hz)),
        fun h => le_csInf (hn.image _) ?_⟩
      rintro _ ⟨z,hz,rfl⟩
      exact h hz
    rw [e,caps,test_mask (isClosed_le continuous_const c)]
    simp only [mem_ofPred_eq,offset,le_sub_iff_add_le,add_comm y]
  rw [l,u]
  have code (p : P) :
      corridor M (applyPose (place B R y) p) ↔
      Fits M ((R *ᵥ p) 0+dx B R) ((R *ᵥ p) 1+y) ((R *ᵥ p) 2+dz B R) :=
    corridor_iff_pos hm _
  constructor
  · intro legal
    have k := fun p hp => (code p).mp (legal.2 p hp)
    exact ⟨⟨fun p hp => (k p hp).2.1,fun p hp z => (k p hp).2.2.2.2.2.resolve_right z.not_ge⟩,
      fun p hp => (k p hp).2.2.1,fun p hp x => (k p hp).2.2.2.2.1.resolve_left x.not_ge⟩
  · rintro ⟨⟨l,f⟩,u,g⟩
    refine ⟨ha.1,fun p hp => (code p).mpr ?_⟩
    obtain ⟨x,z⟩ := (bounds hm hc hb ha).2.2 p hp
    exact ⟨x,l p hp,u p hp,z,or_iff_not_imp_left.mpr (fun h => g p hp (lt_of_not_ge h)),
      or_iff_not_imp_right.mpr (fun h => f p hp (lt_of_not_ge h))⟩

theorem interval (hm : 0 < M) (hc : IsCompact B) (hb : B.Nonempty) (h : R ∈ feasible M B) :
    baseAt M B R R ≤ topAt M B R R := by
  obtain ⟨a,ha⟩ := h
  have e := (allowed hm hc hb ⟨a,ha⟩).mp (press_path hm hc hb ha).target_mem
  exact e.1.trans e.2

theorem link_by (hm : 0 < M) (hc : IsCompact B) (hb : B.Nonempty) {U : Set Mat}
    (path : JoinedIn U R S) {f : Mat → ℝ} (cf : Continuous f)
    (valid : ∀ T ∈ U, place B T (f T) ∈ legal M B) : linked M B R S := by
  have lift : JoinedIn (legal M B) (place B R (f R)) (place B S (f S)) := by
    refine (path.map (place_cont hc cf).continuousOn).mono ?_
    rintro _ ⟨T,hT,rfl⟩
    exact valid T hT
  intro a b ha h'
  exact (same hm hc hb R a _ ha lift.source_mem).trans
    (lift.trans (same hm hc hb S _ b lift.target_mem h'))

theorem fixed_x (hm : 0 < M) (hc : IsCompact B) (hb : B.Nonempty)
    (h : JoinedIn (row (feasible M B) 0 R) R S) : linked M B R S := by
  apply link_by hm hc hb h (top_cont hc M R)
  rintro T ⟨hT,same⟩
  have x : dx B R = dx B T := by simp only [dx,same]
  have e : caps M B R = caps M B T := by simp only [caps,x,same]
  have he : topAt M B R T = topAt M B T T := by rw [topAt,e]; rfl
  rw [he,allowed hm hc hb hT]
  exact ⟨interval hm hc hb hT,le_rfl⟩

theorem fixed_z (hm : 0 < M) (hc : IsCompact B) (hb : B.Nonempty)
    (h : JoinedIn (row (feasible M B) 2 R) R S) : linked M B R S := by
  apply link_by hm hc hb h (base_cont hc M R)
  rintro T ⟨hT,same⟩
  have z : dz B R = dz B T := by simp only [dz,same]
  have e : floors M B R = floors M B T := by simp only [floors,z,same]
  have he : baseAt M B R T = baseAt M B T T := by rw [baseAt,e]; rfl
  rw [he,allowed hm hc hb hT]
  exact ⟨le_rfl,interval hm hc hb hT⟩

#print axioms comp_cont
#print axioms place_cont
#print axioms bounds
#print axioms between
#print axioms press_path
#print axioms heights
#print axioms vertical
#print axioms same
#print axioms trans
#print axioms symm
#print axioms mask_compact
#print axioms mask_nonempty
#print axioms offset_cont
#print axioms top_cont
#print axioms base_cont
#print axioms test_mask
#print axioms allowed
#print axioms interval
#print axioms link_by
#print axioms fixed_x
#print axioms fixed_z

end
end OrourkeSofa.Remote.PoseLift
