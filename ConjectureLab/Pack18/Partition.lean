module

public import ConjectureLab.Pack18.PartitionData

/-! # Every strictly smaller packing reaches a listed terminal domain. -/
@[expose] public section
namespace ConjectureLab.Pack18

def Terminal (i : ClassId) (cs : Region) : Prop :=
  ∀ (L : ℝ) (p : Mark → Pose), 4 < L → L < H → Scene L (holes i) p → Satisfies p cs → False

theorem terminal_count : (regionsTable.map List.length).sum = 428 := by decide +kernel

theorem covered {L : ℝ} {p : Mark → Pose} {i : ClassId} (h : Scene L (holes i) p) :
    ∃ cs ∈ regions i, ∃ q, Scene L (holes i) q ∧ Satisfies q cs := by
  obtain ⟨q,s,ht⟩ := h.pad
  exact CutTree.sound (checked_partitions i) s ht (by simp [Satisfies])

theorem reaches_terminal {L : ℝ} {q : Fin 18 → Tile} (small : L ≤ U)
    (h : Centered L q) :
    ∃ (i : ClassId) (cs : Region), cs ∈ regions i ∧
      ∃ p, Scene L (holes i) p ∧ Satisfies p cs := by
  obtain ⟨i,p,sc⟩ := canonical small h
  exact ⟨i,covered sc⟩

theorem exclude_of_terminals {i : ClassId}
    (done : ∀ cs ∈ regions i, Terminal i cs) : Excluded i := by
  intro L p large small h
  obtain ⟨cs,mem,q,sc,hc⟩ := covered h
  exact done cs mem L q large small sc hc

theorem support_of_terminals (done : ∀ i, ∀ cs ∈ regions i, Terminal i cs) :
    CenteredSupport :=
  centered_of_exclusions fun i => exclude_of_terminals (done i)

theorem minimum_of_terminals (done : ∀ i, ∀ cs ∈ regions i, Terminal i cs) :
    IsLeast {L : ℝ | ∃ p : Fin 18 → Tile, isPacking L p} H :=
  minimum_of_centered_support (support_of_terminals done)

end ConjectureLab.Pack18
