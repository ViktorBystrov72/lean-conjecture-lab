module

public import ConjectureLab.Pack18.Replay

/-! # Reusing an obstruction on a subset of the occupied rack -/
@[expose] public section
namespace ConjectureLab.Pack18.Clip

def Includes (mask : Nat) (i : ClassId) (g : Nat) :=
  ∀ m : Mark, mask.testBit m → m ∉ (holes i).image (labels (isometry g))

instance (mask : Nat) (i : ClassId) (g : Nat) : Decidable (Includes mask i g) := by
  unfold Includes
  infer_instance

theorem exclude_subset {mask : Nat} (bad : Impossible ⟨mask,[]⟩)
    (i : ClassId) (g : Nat) (yes : Includes mask i g) : Excluded i := by
  intro L p _ small h
  exact bad L (moved (isometry g) p) (scene_to_instance (small.trans window.2).le
    (h.transport (isometry g)) yes (by simp [Satisfies]))

def Covers (mask : Nat) (cases : List (ClassId × Nat)) :=
  cases.all fun e => decide (Includes mask e.1 e.2)

theorem exclude_many {mask : Nat} {cases : List (ClassId × Nat)} (bad : Impossible ⟨mask,[]⟩)
    (ok : Covers mask cases) : ∀ i ∈ cases.map Prod.fst, Excluded i := by
  intro i hi
  obtain ⟨⟨j,g⟩,hj,rfl⟩ := List.mem_map.mp hi
  unfold Covers at ok
  have hx := List.all_eq_true.mp ok (j,g) hj
  exact exclude_subset bad j g (of_decide_eq_true hx)

end ConjectureLab.Pack18.Clip
