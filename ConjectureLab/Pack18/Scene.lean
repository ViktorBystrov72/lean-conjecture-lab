module

public import ConjectureLab.Pack18.Ownership

/-! # The only unused labels form a three-element set. -/
@[expose] public section
namespace ConjectureLab.Pack18

/-- Only the poses at occupied marks are constrained. -/
structure Scene (L : ℝ) (holes : Finset Mark) (p : Mark → Pose) : Prop where
  valid : ∀ i ∉ holes, Owns L (p i) i
  disjoint : ∀ i ∉ holes, ∀ j ∉ holes, i ≠ j →
    Disjoint (p i).openSquare (p j).openSquare

theorem assignment {L : ℝ} {q : Fin 18 → Tile} (small : L ≤ U)
    (pack : Centered L q) :
    ∃ (f : Fin 18 → Mark) (p : Fin 18 → Pose),
      Function.Injective f ∧ (∀ i, Owns L (p i) (f i)) ∧
      ∀ i j, i ≠ j → Disjoint (p i).openSquare (p j).openSquare := by
  choose p fit sub using fun i => pose_of_tile (pack.1 i) (pack.2.1 i)
  choose f owns using fun i => (fit i).has_owner small
  have apart (i j) (hij : i ≠ j) : Disjoint (p i).openSquare (p j).openSquare :=
    (pack.2.2 i j hij).mono (sub i) (sub j)
  refine ⟨f, p, ?_, owns, apart⟩
  intro i j he
  by_contra diff
  have hi := (owns i).open_mark
  rw [he] at hi
  exact Set.disjoint_left.mp (apart i j diff) hi (owns j).open_mark

/-- The unused marks have cardinality exactly three. -/
theorem three_unused {L : ℝ} {q : Fin 18 → Tile} (small : L ≤ U)
    (pack : Centered L q) :
    ∃ (holes : Finset Mark) (p : Mark → Pose), holes.card = 3 ∧ Scene L holes p := by
  obtain ⟨f,p,inj,owns,apart⟩ := assignment small pack
  let holes := (Finset.univ.image f)ᶜ
  let g := Function.invFun f
  have chosen (i : Mark) (hi : i ∉ holes) : f (g i) = i := by
    simp only [holes,Finset.mem_compl,not_not,Finset.mem_image,Finset.mem_univ,true_and] at hi
    exact Function.invFun_eq hi
  refine ⟨holes, fun i => p (g i), ?_, ?_, ?_⟩
  · simp only [holes,Finset.card_compl,Finset.card_image_of_injective _ inj,
      Finset.card_univ, Fintype.card_fin, Mark]
  · intro i hi
    simpa only [chosen i hi] using owns (g i)
  · intro i hi j hj ne
    exact apart _ _ fun eq => ne ((chosen i hi).symm.trans ((congrArg f eq).trans (chosen j hj)))

theorem exists_triple {L : ℝ} {q : Fin 18 → Tile} (small : L ≤ U)
    (pack : Centered L q) :
    ∃ (a b c : Mark) (p : Mark → Pose), a < b ∧ b < c ∧ Scene L {a,b,c} p := by
  obtain ⟨holes,p,hcard,scene⟩ := three_unused small pack
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp hcard
  rcases lt_or_gt_of_ne hab with ab|ba
  · rcases lt_or_gt_of_ne hbc with bc|cb
    · exact ⟨a,b,c,p,ab,bc,scene⟩
    · rcases lt_or_gt_of_ne hac with ac|ca
      · exact ⟨a,c,b,p,ac,cb,by convert scene using 1; ext; simp; tauto⟩
      · exact ⟨c,a,b,p,ca,ab,by convert scene using 1; ext; simp; tauto⟩
  · rcases lt_or_gt_of_ne hac with ac|ca
    · exact ⟨b,a,c,p,ba,ac,by convert scene using 1; ext; simp; tauto⟩
    · rcases lt_or_gt_of_ne hbc with bc|cb
      · exact ⟨b,c,a,p,bc,ca,by convert scene using 1; ext; simp; tauto⟩
      · exact ⟨c,b,a,p,cb,ba,by convert scene using 1; ext; simp; tauto⟩

end ConjectureLab.Pack18
