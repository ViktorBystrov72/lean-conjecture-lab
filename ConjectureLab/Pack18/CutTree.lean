module

public import ConjectureLab.Pack18.Cuts
public import ConjectureLab.Pack18.Reduction

/-! # Proof trees preserving all continuous pose configurations, including ties. -/
@[expose] public section
namespace ConjectureLab.Pack18

inductive CutTree where
  | leaf (index : Nat)
  | fork (test : Test) (lower higher : CutTree)
  | mirror (s : Mirror) (rest : CutTree)

def AllAngles (p : Mark → Pose) : Prop :=
  ∀ i, (p i).t ∈ Set.Icc (0:ℝ) 1

/-- Unused labels can be assigned arbitrary chart values. -/
theorem Scene.pad {L : ℝ} {hs : Finset Mark} {p : Mark → Pose} (sc : Scene L hs p) :
    ∃ q, Scene L hs q ∧ AllAngles q := by
  let q := fun i => if i ∈ hs then (⟨0,0,0⟩ : Pose) else p i
  refine ⟨q, ⟨?_,?_⟩,?_⟩
  · intro i hi
    simpa only [q,ite_eq_right hi] using sc.valid i hi
  · intro i hi j hj ne
    simpa only [q,ite_eq_right hi,ite_eq_right hj] using sc.disjoint i hi j hj ne
  · intro i
    by_cases hi : i ∈ hs
    · simp [q,hi]
    · simpa only [q,ite_eq_right hi] using (sc.valid i hi).chart

theorem AllAngles.push {p : Mark → Pose} (ht : AllAngles p) (s : Mirror) :
    AllAngles (s.reindex p) :=
  fun i => (Angle.reflection (ht (s.perm i))).1

def strong (haveCuts goal : Region) : Bool :=
  goal.all fun c => haveCuts.any fun d => d.entails c

theorem strong_sound {p : Mark → Pose} {known goal : Region}
    (ok : strong known goal = true) (h : Satisfies p known) : Satisfies p goal := by
  intro c hc
  obtain ⟨d,hd,le⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok c hc)
  exact Cut.entails_sound le (h d hd)

namespace CutTree

def check (cases : List Region) (target : Finset Mark) :
    Finset Mark → Region → CutTree → Bool
  | hs, path, .leaf k =>
    decide (hs = target) && match cases[k]? with
      | none => false
      | some goal => strong path goal
  | hs, path, .fork t lo hi =>
    check cases target hs (⟨t,true⟩::path) lo &&
      check cases target hs (⟨t,false⟩::path) hi
  | hs, path, .mirror s rest =>
    check cases target (hs.image s.perm) (path.map (Cut.push s)) rest

theorem sound {cases : List Region} {target hs : Finset Mark} {path : Region}
    {tree : CutTree} {p : Mark → Pose} {L : ℝ}
    (ok : tree.check cases target hs path = true) (scene : Scene L hs p)
    (ht : AllAngles p) (hyp : Satisfies p path) :
    ∃ cs ∈ cases, ∃ q, Scene L target q ∧ Satisfies q cs := by
  induction tree generalizing hs path p with
  | leaf k =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨rfl,ok⟩ := ok
    cases h : cases[k]? with
    | none => simp [h] at ok
    | some goal =>
      rw [h] at ok
      exact ⟨goal,List.mem_of_getElem? h,p,scene,strong_sound ok hyp⟩
  | fork t lo hi left right =>
    rw [check,Bool.and_eq_true] at ok
    rcases le_total (t.val p) 0 with h | h
    · apply left ok.1 scene ht
      intro c hc
      rcases List.mem_cons.mp hc with rfl|rest
      · exact h
      · exact hyp _ rest
    · apply right ok.2 scene ht
      intro c hc
      rcases List.mem_cons.mp hc with rfl|rest
      · exact h
      · exact hyp _ rest
  | mirror s rest ih =>
    rw [check] at ok
    exact ih ok (s.transport scene) (ht.push s) (hyp.push ht s)

end CutTree
end ConjectureLab.Pack18
