module

public import ConjectureLab.CollatzCoalescenceHigh

/-!
# Consecutive starts with a common target and clock
-/

@[expose] public section
namespace ConjectureLab.Collatz.Coalescence

open Partners

open Census Delays Fusion Finset

variable {h k d p q x y L : ℕ}

theorem size_split (h k d y : ℕ) :
    size (h+k) (d+1) y = size k (d+1) y + (high h (h+k) 1 d y).card := by
  have a := split_at (d:=d+1) (Nat.zero_le _) h k y
  simp [via,zero_odd] at a
  have b := card_filter_add_card_filter_not (s:=fibre (h+k) (d+1) y)
    (fun x => oddSteps h x = 0)
  rw [a] at b
  simpa only [size,high,add_comm 1 d,Nat.one_le_iff_ne_zero,ne_eq] using b.symm

theorem size_shift (h k d y : ℕ) :
    size (h+k) (d+1) y ≤ size k (d+1) y + h*size (h+k) d y := by
  rw [size_split]
  apply Nat.add_le_add_left
  simpa only [Nat.choose_one_right] using
    high_bound (Nat.le_add_right h k) 1 d y

/-- All L+1 starts, including the left endpoint, must belong to the fibre. -/
def windows (L k d y : ℕ) :=
  (fibre k d y).filter fun x => ∀ i ∈ range (L+1), x+i ∈ fibre k d y

theorem windows_mem :
    x ∈ windows L k d y ↔ ∀ i ≤ L, x+i ∈ fibre k d y := by
  simp only [windows,mem_filter,mem_range,Nat.lt_succ_iff]
  exact ⟨And.right,fun e => ⟨e 0 (Nat.zero_le _),e⟩⟩

theorem windows_path :
    x ∈ windows L k d y ↔ Path k d x y ∧ Run k x L := by
  rw [windows_mem]
  refine ⟨fun h => ?_,fun ⟨a,b⟩ i l => ?_⟩
  · have a : Path k d x y := mem.mp (h 0 (Nat.zero_le _))
    exact ⟨a,fun i l => ⟨a.1.trans (mem.mp (h i l)).1.symm,
      a.2.trans (mem.mp (h i l)).2.symm⟩⟩
  exact mem.mpr ⟨(b i l).1.symm.trans a.1,(b i l).2.symm.trans a.2⟩

theorem windows_clock :
    x ∈ windows L k d 4 ↔ Clock x (k+2) d ∧ ∀ i ≤ L, Arrival (x+i) (k+2+d) := by
  rw [windows_mem]
  refine ⟨fun a => ⟨first_visit.mp (a 0 (Nat.zero_le _)),
    fun i l => (first_visit.mp (a i l)).first.2⟩,fun ⟨a,b⟩ i l => first_visit.mpr ?_⟩
  induction i with
  | zero => exact a
  | succ i ih => exact (adjacent_clock (ih (by omega))).mp (b (i+1) l)

end ConjectureLab.Collatz.Coalescence
