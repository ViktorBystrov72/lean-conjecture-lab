module

public import ConjectureLab.CollatzTallySchedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Nine ternary words from the lap at 47

The maximum reference vertex is 890, so the exact count and
timing rule hold from 297 upwards. In particular they apply to
every orbit that could disprove the ordinary conjecture.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Tally
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation

variable {Y : ℕ → ℕ} {z t i j q v : ℕ}

def ref (i : ℕ) := track 47 24 i

theorem reference : Base ref 27 17 := base_27

def words : List ℕ := [243,183,207,351,891,669,335,189,95]

def Visit (z : ℕ) : Prop := ∃ a, z / 3^a ∈ words

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem table : ((List.range 27).filter (fun i => ref i%2==0)).map
    (fun i => ref i+1) = words := by decide +kernel

theorem visit_iff : Visit z ↔ Seen ref 27 z := by
  unfold Visit
  rw [← table]
  simp only [List.mem_map,List.mem_filter,List.mem_range,beq_iff_eq]
  constructor
  · rintro ⟨a,i,⟨lt,even⟩,e⟩
    exact ⟨i,lt,even,a,e.symm⟩
  · rintro ⟨i,lt,even,a,e⟩
    exact ⟨a,i,⟨lt,even⟩,e.symm⟩

set_option maxRecDepth 4096 in
theorem ceiling : ∀ i : Fin 27, ref i.val ≤ 890 := by decide +kernel

theorem high_ref (h : 297 ≤ z) : High ref 27 z := by
  intro i hi
  exact (ceiling ⟨i,hi⟩).trans (by omega)

open scoped Classical in
def visits (Y : ℕ → ℕ) (q : ℕ) := ((range q).filter (fun j => Visit (Y j))).card

theorem visit_count (Y : ℕ → ℕ) (q : ℕ) : total ref 27 Y q = visits Y q := by
  rw [size reference]
  unfold visits times
  apply congrArg Finset.card
  ext j
  simp only [mem_filter,visit_iff]

theorem nine (d : Lap Y q v) (hi : ∀ j < q, 297 ≤ Y j) :
    q*17 + visits Y q = 27*v := by
  rw [← visit_count]
  exact determinant reference.toLap d (fun j hj => high_ref (hi j hj))

theorem between (hi : ∀ k ≤ t, 297 ≤ Y k)
    (walk : ∀ k < t, Allowed (Y k) (Y (k+1))) (pos : 0 < t)
    (li : i < 27) (lj : j < 27) (start : Code (ref i) (Y 0)) (finish : Code (ref j) (Y t))
    (none : ∀ k, 0 < k → k < t → ¬Visit (Y k)) :
    i+t+8 ≡ j [MOD 27] := by
  have h := consecutive reference (fun k le => high_ref (hi k le)) walk pos li lj start finish
    (fun k p l e => none k p l (visit_iff.mpr e))
  unfold Nat.ModEq at *
  omega

end
end Tally
end ConjectureLab.Collatz
