module

public import ConjectureLab.Orourke.RemoteSpace

/-!
# From actual passages to rotation tests and back

The forward direction uses the whole connected orientation trace. The
reverse direction lifts a separate path in each retained cell and joins
the lifts at the common rotation. Both axial end slides are included.
-/

@[expose] public section

namespace OrourkeSofa.Remote

open Set RemoteGrid RemoteGraph

noncomputable section

variable {B : Set P} {q : Q} {g : Pose}

theorem of_lower (hg : g ∈ positions B) (hs : ∀ p ∈ B, rot g.1 p 2 + g.2 2 ≤ 1) :
    accepts false 1 g.1 (pts B) := by
  change Lower _ _ _ _
  constructor
  · intro i j
    have hh := (hg.2 _ j.property).2.2.2.1
    have hi := hs _ i.property
    dsimp [pts]
    linarith
  · intro i j k
    have hx := (hg.2 _ j.property).1
    have hy := (hg.2 _ k.property).2.1
    dsimp [pts]
    rcases (hg.2 _ i.property).2.2.2.2.1 with h|h
    · left; linarith
    · right; linarith

theorem of_upper (hg : g ∈ positions B) (hs : ∀ p ∈ B, 0 ≤ rot g.1 p 0 + g.2 0) :
    accepts true 1 g.1 (pts B) := by
  change Upper _ _ _ _
  constructor
  · intro i j
    have hx := (hg.2 _ i.property).1
    have hj := hs _ j.property
    dsimp [pts]
    linarith
  · intro i j k
    have hz := (hg.2 _ j.property).2.2.2.1
    have hy := (hg.2 _ k.property).2.2.1
    dsimp [pts]
    rcases (hg.2 _ i.property).2.2.2.2.2 with h|h
    · right; linarith
    · left; linarith

theorem one_label (hb : B ⊆ box) (hg : g ∈ positions B) :
    ∃ l, accepts l 1 g.1 (pts B) := by
  by_cases hz : ∀ p ∈ B, rot g.1 p 2 + g.2 2 ≤ 1
  · exact ⟨false, of_lower hg hz⟩
  push Not at hz
  obtain ⟨p,hp,hz⟩ := hz
  have hy := ((hg.2 p hp).2.2.2.2.2).resolve_right (not_le.mpr hz)
  refine ⟨true, of_upper hg ?_⟩
  intro r hr
  exact ((hg.2 r hr).2.2.2.2.1).resolve_right (by
    intro h
    have hh := coord_span hg.1 (hb hp) (hb hr) 1
    linarith)

theorem end_tests (hg : g ∈ positions B) (he : exitArm B g) :
    accepts true 1 g.1 (pts B) ∧ tall 1 g.1 (pts B) := by
  refine ⟨of_upper hg (fun p hp => (he p hp).1), ?_⟩
  intro i j
  have h₁ := (hg.2 _ i.property).2.2.1
  have h₂ := (he _ j.property).2
  dsimp [pts]
  linarith

def minimum (B : Set P) (q : Q) (i : Fin 3) : ℝ := sInf ((fun p => rot q p i) '' B)
def maximum (B : Set P) (q : Q) (i : Fin 3) : ℝ := sSup ((fun p => rot q p i) '' B)

private lemma compact_slice {f : Q → P → ℝ} (hc : IsCompact B) (q : Q)
    (hf : Continuous (fun z : Q × P => f z.1 z.2)) : IsCompact (f q '' B) := by
  have hh : Continuous (fun p : P => (q,p)) := continuous_const.prodMk continuous_id
  exact hc.image (hf.comp hh)

lemma compact_values (hc : IsCompact B) (q : Q) (i : Fin 3) :
    IsCompact ((fun p => rot q p i) '' B) :=
  compact_slice (f:=fun u v => rot u v i) hc q (coord_cont i)

lemma attained_min (hc : IsCompact B) (hne : B.Nonempty) (q : Q) (i : Fin 3) :
    ∃ p : B, rot q p i = minimum B q i := by
  obtain ⟨p,hp,h⟩ := (compact_values hc q i).sInf_mem (hne.image _)
  exact ⟨⟨p,hp⟩,h⟩

lemma attained_max (hc : IsCompact B) (hne : B.Nonempty) (q : Q) (i : Fin 3) :
    ∃ p : B, rot q p i = maximum B q i := by
  obtain ⟨p,hp,h⟩ := (compact_values hc q i).sSup_mem (hne.image _)
  exact ⟨⟨p,hp⟩,h⟩

lemma bounds (hc : IsCompact B) {p : P} (hp : p ∈ B) (q : Q) (i : Fin 3) :
    minimum B q i ≤ rot q p i ∧ rot q p i ≤ maximum B q i :=
  ⟨csInf_le (compact_values hc q i).bddBelow ⟨p,hp,rfl⟩,
   le_csSup (compact_values hc q i).bddAbove ⟨p,hp,rfl⟩⟩

lemma width (hc : IsCompact B) (hne : B.Nonempty) (q : Q) (i : Fin 3) {w : ℝ}
    (h : Slab w (fun p : B => rot q p i)) : maximum B q i - minimum B q i ≤ w := by
  obtain ⟨p,hp⟩ := attained_max hc hne q i
  obtain ⟨r,hr⟩ := attained_min hc hne q i
  rw [← hp, ← hr]
  exact h p r

lemma spanY (hc : IsCompact B) (hne : B.Nonempty) (hb : B ⊆ box) (hq : q ∈ face) :
    maximum B q 1 - minimum B q 1 ≤ 7 :=
  width hc hne _ _ (fun p r => (coord_span hq (hb p.property) (hb r.property) 1).le)

def shifted (B : Set P) (q : Q) (y dx dz : ℝ) : Pose :=
  (q, ![1-maximum B q 0+dx, y, -minimum B q 2+dz])

def placement (B : Set P) (l : Bool) (q : Q) : Pose :=
  shifted B q (if l then 9-maximum B q 1 else -minimum B q 1) 0 0

lemma placement_cont (hc : IsCompact B) (l : Bool) : Continuous (placement B l) := by
  have hmin (i : Fin 3) : Continuous (fun q => minimum B q i) :=
    hc.continuous_sInf (f:=fun q p => rot q p i) (coord_cont i)
  have hmax (i : Fin 3) : Continuous (fun q => maximum B q i) :=
    hc.continuous_sSup (f:=fun q p => rot q p i) (coord_cont i)
  refine continuous_id.prodMk (continuous_pi ?_)
  intro i
  fin_cases i
  · exact (continuous_const.sub (hmax 0)).add continuous_const
  · cases l
    · exact (hmin 1).neg
    · exact continuous_const.sub (hmax 1)
  · exact (hmin 2).neg.add continuous_const

theorem place_fits (hc : IsCompact B) (hne : B.Nonempty) (hb : B ⊆ box)
    (hq : q ∈ face) (l : Bool) (h : accepts l 1 q (pts B)) :
    placement B l q ∈ positions B := by
  obtain ⟨x,hx⟩ := attained_max hc hne q 0
  obtain ⟨z,hz⟩ := attained_min hc hne q 2
  obtain ⟨a,ha⟩ := attained_min hc hne q 1
  obtain ⟨b,hb'⟩ := attained_max hc hne q 1
  have hy := spanY hc hne hb hq
  refine ⟨hq,?_⟩
  intro p hp
  have h₁ := (bounds hc hp q 0).2
  have h₂ := (bounds hc hp q 1).1
  have h₃ := (bounds hc hp q 1).2
  have h₄ := (bounds hc hp q 2).1
  let w : B := ⟨p,hp⟩
  cases l
  · change Lower _ _ _ _ at h
    have hs : rot q p 2 - rot q z 2 ≤ 1 := h.1 w z
    have hw : rot q x 0 - rot q p 0 ≤ 1 ∨ rot q p 1 - rot q a 1 ≤ 1 := h.2 w x a
    change Translation.Fits 7 (rot q p 0 + (1-maximum B q 0+0))
      (rot q p 1 + -minimum B q 1) (rot q p 2 + (-minimum B q 2+0))
    refine ⟨by linarith,by linarith,by linarith,by linarith,?_,Or.inr (by linarith)⟩
    rcases hw with h'|h'
    · left; linarith
    · right; linarith
  · change Upper _ _ _ _ at h
    have hs : rot q x 0 - rot q p 0 ≤ 1 := h.1 x w
    have hw : rot q p 2 - rot q z 2 ≤ 1 ∨ rot q b 1 - rot q p 1 ≤ 1 := h.2 w z b
    change Translation.Fits 7 (rot q p 0 + (1-maximum B q 0+0))
      (rot q p 1 + (9-maximum B q 1)) (rot q p 2 + (-minimum B q 2+0))
    refine ⟨by linarith,by linarith,by linarith,by linarith,Or.inl (by linarith),?_⟩
    rcases hw with h'|h'
    · right; linarith
    · left; linarith

lemma shift_cont (B : Set P) (q : Q) {y x z : ℝ → ℝ}
    (hy : Continuous y) (hx : Continuous x) (hz : Continuous z) :
    Continuous (fun t => shifted B q (y t) (x t) (z t)) := by
  refine continuous_const.prodMk (continuous_pi ?_)
  intro i
  fin_cases i
  · exact continuous_const.add hx
  · exact hy
  · exact continuous_const.add hz

lemma travel (hc : IsCompact B) (hne : B.Nonempty) (hb : B ⊆ box)
    (hq : q ∈ face) (hl : accepts false 1 q (pts B)) (hu : accepts true 1 q (pts B)) :
    JoinedIn (positions B) (placement B false q) (placement B true q) := by
  change Lower 1 _ _ _ at hl
  change Upper 1 _ _ _ at hu
  have hx := width hc hne q 0 hu.1
  have hz := width hc hne q 2 hl.1
  let y := fun t : ℝ => -minimum B q 1 + t*(9-maximum B q 1+minimum B q 1)
  have hy : Continuous y := by unfold y; fun_prop
  have e₀ : y 0 = -minimum B q 1 := by simp [y]
  have e₁ : y 1 = 9-maximum B q 1 := by unfold y; ring
  refine JoinedIn.ofLine
    (shift_cont B q hy (x:=fun _ => 0) (z:=fun _ => 0) continuous_const
      continuous_const).continuousOn ?_ ?_ ?_
  · rw [e₀]; rfl
  · rw [e₁]; rfl
  rintro _ ⟨t,ht,rfl⟩
  have h := spanY hc hne hb hq
  have hgap : 0 ≤ 9-maximum B q 1+minimum B q 1 := by linarith
  have hyt : -minimum B q 1 ≤ y t ∧ y t ≤ 9-maximum B q 1 := by
    unfold y
    exact ⟨le_add_of_nonneg_right (mul_nonneg ht.1 hgap),
      by linarith [mul_le_mul_of_nonneg_right ht.2 hgap]⟩
  refine ⟨hq, ?_⟩
  intro p hp
  obtain ⟨x₁,x₂⟩ := bounds hc hp q 0
  obtain ⟨y₁,y₂⟩ := bounds hc hp q 1
  obtain ⟨z₁,z₂⟩ := bounds hc hp q 2
  change Translation.Fits 7 (rot q p 0 + (1-maximum B q 0+0))
    (rot q p 1 + y t) (rot q p 2 + (-minimum B q 2+0))
  exact ⟨by linarith,by linarith [hyt.1],by linarith [hyt.2],by linarith,
    Or.inl (by linarith),Or.inr (by linarith)⟩

lemma switch (hc : IsCompact B) (hne : B.Nonempty) (hb : B ⊆ box) (hq : q ∈ face)
    {l r : Bool} (hl : accepts l 1 q (pts B)) (hr : accepts r 1 q (pts B)) :
    JoinedIn (positions B) (placement B l q) (placement B r q) := by
  cases l <;> cases r
  · exact .refl (place_fits hc hne hb hq _ hl)
  · exact travel hc hne hb hq hl hr
  · exact (travel hc hne hb hq hr hl).symm
  · exact .refl (place_fits hc hne hb hq _ hl)

lemma approach (hc : IsCompact B) (hne : B.Nonempty) (hb : B ⊆ box)
    (hq : north ∈ face) : ∃ g, entry B g ∧
    JoinedIn (positions B) g (placement B false north) := by
  let y := -minimum B north 1
  have hs : ∀ p ∈ B, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      rot north p 0 + (1-maximum B north 0 + -t) ≤ 1-t ∧
      0 ≤ rot north p 1 + y ∧ rot north p 1 + y ≤ 1 ∧
      0 ≤ rot north p 2 + (-minimum B north 2+0) ∧
      rot north p 2 + (-minimum B north 2+0) ≤ 1 := by
    intro p hp t _ _
    have hx := (bounds hc hp north 0).2
    have hy := (bounds hc hp north 1).1
    have hz := (bounds hc hp north 2).1
    obtain ⟨a,ha⟩ := attained_min hc hne north 1
    obtain ⟨b,he⟩ := attained_min hc hne north 2
    have h₁ := (hb a.property).2.1.1
    have h₂ := (hb b.property).2.2.1
    have h₃ := (hb hp).2.1.2
    have h₄ := (hb hp).2.2.2
    unfold y
    rw [north_rot] at hx hy hz ha he ⊢
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
  refine ⟨shifted B north y (-1) 0, ⟨rfl,?_⟩,JoinedIn.symm ?_⟩
  · intro p hp
    obtain ⟨a,_,b,_,c⟩ := hs p hp 1 zero_le_one le_rfl
    rw [sub_self] at a
    exact ⟨a,b,c⟩
  refine JoinedIn.ofLine
    (shift_cont B north (y:=fun _ => y) (x:=fun t => -t) (z:=fun _ => 0)
      continuous_const continuous_id.neg continuous_const).continuousOn ?_ rfl ?_
  · simp only [neg_zero]; rfl
  rintro _ ⟨t,ht,rfl⟩
  refine ⟨hq, ?_⟩
  intro p hp
  obtain ⟨a,b,c,d,e⟩ := hs p hp t ht.1 ht.2
  exact ⟨a.trans (sub_le_self _ ht.1),b,c.trans (by norm_num : (1:ℝ) ≤ 7+2),d,
    Or.inr c,Or.inr e⟩

lemma depart (hc : IsCompact B) (hne : B.Nonempty) (hq : q ∈ face)
    (hu : accepts true 1 q (pts B)) (ht : tall 1 q (pts B)) :
    ∃ g, exitArm B g ∧ JoinedIn (positions B) (placement B true q) g ∧
      ∀ p ∈ B, 1 ≤ rot g.1 p 2 + g.2 2 := by
  change Upper 1 _ _ _ at hu
  have hx := width hc hne q 0 hu.1
  have hy := width hc hne q 1 ht
  let y := 9-maximum B q 1
  have hs (p : P) (hp : p ∈ B) :
      0 ≤ rot q p 0 + (1-maximum B q 0+0) ∧ 8 ≤ rot q p 1 + y := by
    have h₁ := (bounds hc hp q 0).1
    have h₂ := (bounds hc hp q 1).1
    unfold y
    constructor <;> linarith
  refine ⟨shifted B q y 0 1,hs,?_,?_⟩
  · refine JoinedIn.ofLine
      (shift_cont B q (y:=fun _ => y) (x:=fun _ => 0) (z:=id)
        continuous_const continuous_const continuous_id).continuousOn rfl rfl ?_
    rintro _ ⟨t,h,rfl⟩
    refine ⟨hq,?_⟩
    intro p hp
    have h₁ := (bounds hc hp q 0).2
    have h₂ := (bounds hc hp q 1).2
    have h₃ := (bounds hc hp q 2).1
    obtain ⟨h₄,h₅⟩ := hs p hp
    change Translation.Fits 7 (rot q p 0 + (1-maximum B q 0+0))
      (rot q p 1 + y) (rot q p 2 + (-minimum B q 2+t))
    unfold y at *
    exact ⟨by linarith,by linarith,by linarith,by linarith [h.1],
      Or.inl h₄,Or.inl (by linarith)⟩
  · intro p hp
    change 1 ≤ rot q p 2 + (-minimum B q 2+1)
    linarith [(bounds hc hp q 2).1]

end
end OrourkeSofa.Remote
