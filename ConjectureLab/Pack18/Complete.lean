module

public import ConjectureLab.Pack18.Tickets

/-! # Assembling class and terminal certificates -/
@[expose] public section
namespace ConjectureLab.Pack18
open Guard

def CheckedLeaves (i : ClassId) : Nat → Prop
  | 0 => True
  | n+1 => CheckedLeaves i n ∧ Leaf i n

theorem CheckedLeaves.get {i : ClassId} {n k : Nat} (h : CheckedLeaves i n) (idx : k < n) :
    Leaf i k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [CheckedLeaves] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ idx) with rfl|lt
    · exact h.2
    · exact ih h.1 lt

theorem checked_class {i : ClassId} {n : Nat} (h : CheckedLeaves i n)
    (count : (regions i).length = n) : Excluded i := by
  apply exclude_of_terminals
  intro cs mem
  obtain ⟨k,read⟩ := List.mem_iff_getElem?.mp mem
  have hk : k < (regions i).length := (List.getElem?_eq_some_iff.mp read).choose
  have ok := h.get (count ▸ hk : k < n)
  unfold Leaf at ok
  rw [List.getD_eq_getElem?_getD,read] at ok
  exact ok

structure Block where
  ids : List ClassId
  valid : ∀ i ∈ ids, Excluded i

def Block.one (i : ClassId) (proof : Excluded i) : Block :=
  ⟨[i],by simpa only [List.forall_mem_singleton] using proof⟩

def Block.covers (all : List Block) : Bool :=
  (List.finRange 187).all fun i => all.any fun b => b.ids.contains i

theorem Block.complete {all : List Block} (h : Block.covers all) : ∀ i, Excluded i := by
  intro i
  obtain ⟨b,_,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i))
  exact b.valid i (List.contains_iff_mem.mp ok)

end ConjectureLab.Pack18
