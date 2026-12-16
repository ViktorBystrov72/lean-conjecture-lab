import RemoteSafeCore
import RemoteShave
import RemoteTimedCarve
import RemoteFrontier

/-!
# All smaller volumes with the same motion, at every positive gap

The replacement can use pieces of spheres outside the old body.
It inherits every legal pose, inlet and outlet of the original body.
-/

namespace OrourkeSofa.Remote.VolumeSets

open Set MeasureTheory Matrix Limit Margins LeftLimit SafeCore
open Grow (piece)
noncomputable section

variable {B : Set P} {M v w : ℝ} {m t : ℚ}

/-- One replacement works simultaneously at all gaps and for all
motions. It suffices to stay inside the body and its open core. -/
theorem replace (hc : IsCompact B) (hb : IsConnected B) (hv : 0 ≤ v) (h : v ≤ vol B) :
    ∃ T, piece (B ∪ core B) T ∧ vol T = v :=
  Shave.trim hc hb subset_union_left (opened B) subset_union_right (full hc) hv h

theorem smaller (hm : 0 < M) (hw : w ∈ physicalVolumes M) (hv : 0 ≤ v) (h : v ≤ w) :
    v ∈ physicalVolumes M := by
  obtain ⟨C,c,k,pass,rfl⟩ := hw
  obtain ⟨T,⟨a,b,s⟩,e⟩ := replace c k hv h
  exact ⟨T,a,b,SafeCore.passage hm s pass,e⟩

theorem relaxed_smaller (hm : 0 < M) (hw : w ∈ relaxedVolumes M) (hv : 0 ≤ v) (h : v ≤ w) :
    v ∈ relaxedVolumes M := by
  obtain ⟨C,c,k,pass,rfl⟩ := hw
  obtain ⟨T,⟨a,b,s⟩,e⟩ := replace c k hv h
  exact ⟨T,a,b,SafeCore.trace hm s pass,e⟩

theorem below_sup (hm : 0 < M) : Ico 0 (valueAt M) ⊆ physicalVolumes M := by
  rintro x ⟨a,b⟩
  obtain ⟨y,hy,g⟩ := exists_lt_of_lt_csSup (RightLimit.nonempty hm) b
  exact smaller hm hy a g.le

theorem above (hm : 0 < M) : physicalVolumes M ⊆ Icc 0 (valueAt M) := by
  intro x hx
  refine ⟨?_,le_csSup (Transfer.bounded hm) hx⟩
  obtain ⟨_,_,_,_,rfl⟩ := hx
  exact ENNReal.toReal_nonneg

theorem closed_iff (hm : 0 < M) :
    physicalVolumes M = Icc 0 (valueAt M) ↔ valueAt M ∈ physicalVolumes M := by
  constructor
  · intro e
    rw [e]
    exact right_mem_Icc.mpr (RightLimit.positive hm).le
  exact fun h => Subset.antisymm (above hm) (fun _ e => smaller hm h e.1 e.2)

theorem open_end (hm : 0 < M) (h : valueAt M ∉ physicalVolumes M) :
    physicalVolumes M = Ico 0 (valueAt M) := by
  refine Subset.antisymm (fun x hx => ?_) (below_sup hm)
  obtain ⟨a,b⟩ := above hm hx
  exact ⟨a,b.lt_of_ne (fun e => h (e ▸ hx))⟩

theorem ordinary (hm : 0 < M) :
    physicalVolumes M = Ico 0 (valueAt M) ∨ physicalVolumes M = Icc 0 (valueAt M) := by
  by_cases h : valueAt M ∈ physicalVolumes M
  · exact Or.inr ((closed_iff hm).mpr h)
  exact Or.inl (open_end hm h)

theorem relaxed (hm : 0 < M) : relaxedVolumes M = Icc 0 (relaxedAt M) := by
  have g := (LeftLimit.maximum hm).1
  refine Subset.antisymm (fun x hx => ⟨?_,g.2 hx⟩) (fun _ e => relaxed_smaller hm g.1 e.1 e.2)
  obtain ⟨_,_,_,_,rfl⟩ := hx
  exact ENNReal.toReal_nonneg

theorem enough (hm : 0 < M) (hv : 0 ≤ v) :
    (∃ y ∈ physicalVolumes M, v ≤ y) ↔ v ∈ physicalVolumes M :=
  ⟨by rintro ⟨y,a,b⟩; exact smaller hm a hv b,fun h => ⟨v,h,le_rfl⟩⟩

theorem real_target (hm : 0 < (m:ℝ)) (hv : 0 ≤ v) :
    v ∈ physicalVolumes m ↔ ∃ R D, ∀ n, 0 < n → TimedPassage.enough m v R D n := by
  rw [← enough hm hv,TimedPassage.passage hm]

theorem exact_test (hm : 0 < (m:ℝ)) (ht : 0 ≤ t) :
    (t:ℝ) ∈ physicalVolumes m ↔ ∃ R D, ∀ n, 0 < n → TimedCarve.search m t R D n := by
  rw [← enough hm (by exact_mod_cast ht : (0:ℝ) ≤ t),TimedCarve.ordinary m hm]

theorem relaxed_target {r : ℝ} (hr : 0 < r) (hm : 0 < M) :
    (M+1)^3*r ∈ relaxedVolumes M ↔ M ≤ Frontier.critical r := by
  rw [← Frontier.at_least hr hm]
  exact ⟨fun h => ⟨_,h,le_rfl⟩,by
    rintro ⟨_,a,b⟩
    exact relaxed_smaller hm a (by positivity) b⟩

theorem lower_approx (hm : 0 < (m:ℝ)) :
    (t:ℝ) < valueAt m ↔
    ∃ q : ℚ, t < q ∧ ∃ R D, ∀ n, 0 < n → TimedCarve.search m q R D n := by
  rw [TimedPassage.strict_value hm]
  simp only [TimedCarve.equivalent]

theorem budget_exact (hm : 0 < M) (hv : 0 ≤ v) {R : ℕ} {D : ℕ → ℕ}
    (h : Schedule.timed M v R D) :
    ∃ B : TopologicalSpace.Compacts P, (B : Set P) ⊆ box ∧ IsConnected (B : Set P) ∧
      v = 8*vol B ∧ ∃ F : Schedule.Motion, (∀ s, F s ∈ CompactFamily.boxOf R) ∧
      Schedule.respects D F ∧ enters (copyAt 2 B) (F 0) ∧ exits M (copyAt 2 B) (F 1) ∧
      ∀ s, F s ∈ legal M (copyAt 2 B) := by
  obtain ⟨C,sub,k,b,F,f,d,en,ex,l⟩ := h
  obtain ⟨T,⟨a,c,s⟩,e⟩ := replace C.isCompact k (show 0 ≤ v/8 by positivity) (by linarith)
  have inside : T ⊆ box := by
    intro p hp
    rcases s hp with i|i
    · exact sub i
    obtain ⟨x,hx,y,hy,u,w⟩ := i 1 SO.one_mem
    simp only [one_mulVec,below] at u w
    obtain ⟨⟨x₀,_⟩,⟨_,x₁⟩,x₂,_⟩ := sub hx
    obtain ⟨⟨_,y₀⟩,⟨y₁,_⟩,_,y₂⟩ := sub hy
    exact ⟨⟨x₀.trans u.1.le,w.1.le.trans y₀⟩,⟨y₁.trans w.2.1.le,u.2.1.le.trans x₁⟩,
      x₂.trans u.2.2.le,w.2.2.le.trans y₂⟩
  have i : copyAt 2 T ⊆ copyAt 2 C ∪ core (copyAt 2 C) := by
    rintro _ ⟨p,hp,rfl⟩
    rcases s hp with j|j
    · exact Or.inl ⟨p,j,rfl⟩
    right
    intro A hA
    obtain ⟨x,hx,y,hy,u,w⟩ := j A hA
    refine ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,?_⟩
    simp only [below,mulVec_smul,Pi.smul_apply,smul_eq_mul] at u w ⊢
    exact ⟨⟨by linarith [u.1],by linarith [u.2.1],by linarith [u.2.2]⟩,
      by linarith [w.1],by linarith [w.2.1],by linarith [w.2.2]⟩
  obtain ⟨g,j,k⟩ := inherits hm i
  exact ⟨⟨T,a⟩,inside,c,show v = 8*vol T by linarith,F,f,d,
    j _ (l 0).1 en,k _ (l 1).1 ex,fun t => g (l t)⟩

#print axioms replace
#print axioms smaller
#print axioms relaxed_smaller
#print axioms below_sup
#print axioms above
#print axioms closed_iff
#print axioms open_end
#print axioms ordinary
#print axioms relaxed
#print axioms enough
#print axioms real_target
#print axioms exact_test
#print axioms relaxed_target
#print axioms lower_approx
#print axioms budget_exact

end
end OrourkeSofa.Remote.VolumeSets
