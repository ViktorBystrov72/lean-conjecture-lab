module

public import ConjectureLab.CollatzMarkerFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The first record returns

Through binary length 46 the record returns have a unique set of
parameters. The exceptional return starts at 47 and leaves the
ordinary path at 377.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Markers
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier

variable {x k p u l y : ℕ}

def recordCheck (p u : ℕ) := decide (3^u < 2^p ∧
  ∀ q < p, ∀ v < q, 3^v < 2^q → 2^p*3^v < 2^q*3^u)

theorem record_iff : Record p u ↔ recordCheck p u = true := by
  simp only [recordCheck,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.gap,fun q lt v _ => h.best q lt v⟩,
    fun h => ⟨h.1,fun q lt v lo => h.2 q lt v (binary_longer lo) lo⟩⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem first_candidates : ∀ p u : Fin 47, u.val+3 ≤ p.val → recordCheck p.val u.val = true →
    (p.val=8 ∧ u.val=5) ∨ (p.val=27 ∧ u.val=17) ∨ (p.val=46 ∧ u.val=29) := by decide +kernel

def candidate (x k : ℕ) : Bool :=
  let y := orbit shortcut k x
  let l := 27-k
  decide (x%2=1 ∧ y%2=1 ∧ 2^l*x < y ∧ 3*y+1 < 2^l*(3*x+1) ∧ oddSteps k x = 17)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem table_check : keys.all (fun x => decide (∀ k : Fin 25, 17 ≤ k.val → candidate x k.val = true →
    x = 47 ∧ k.val = 24)) = true := by decide +kernel

theorem return_27 : Return 27 17 47 24 3 377 :=
  ⟨rfl,⟨by decide +kernel,by decide +kernel⟩,rfl,rfl,by decide,by decide⟩

theorem record_27 : Record 27 17 := record_iff.mpr (by decide +kernel)

theorem only_27 (r : Return 27 17 x k l y) :
    x=47 ∧ k=24 ∧ l=3 ∧ y=377 := by
  have domain := r.small record_27.gap (fun m h => by
    norm_num [Band,gap] at h
    omega)
  have tab := of_decide_eq_true (List.all_eq_true.mp table_check x domain.1)
  have len := r.length
  have tail := r.tail
  have ok : candidate x k = true := by
    simp only [candidate,decide_eq_true_eq,r.segment.1,show 27-k=l by omega]
    exact ⟨r.odd,r.end_odd,r.low,r.high,r.segment.2⟩
  obtain ⟨rfl,rfl⟩ := tab ⟨k,by omega⟩ r.count ok
  exact ⟨rfl,rfl,by omega,r.segment.1.symm.trans (by decide +kernel)⟩

theorem first_records (hi : p ≤ 46) (rec : Record p u) (r : Return p u x k l y) :
    p=27 ∧ u=17 ∧ x=47 ∧ k=24 ∧ l=3 ∧ y=377 := by
  have lim : u+3 ≤ p := by have := r.count; have := r.tail; have := r.length; omega
  rcases first_candidates ⟨p,by omega⟩ ⟨u,by omega⟩ lim (record_iff.mp rec) with
    (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · have h := r.small rec.gap (fun m h => by norm_num [Band,gap] at h; omega)
    omega
  · exact ⟨rfl,rfl,only_27 r⟩
  · have h := r.small rec.gap (fun m h => by norm_num [Band,gap] at h; omega)
    omega

theorem last_failure : ¬Last 27 17 47 := by
  intro h
  have claim := h.after 66 (by decide)
  have eq : orbit shortcut 66 47 = 1 := by decide +kernel
  rw [eq] at claim
  exact claim ((show Near 1 27 17 from by constructor <;> decide).initial (by decide))

end
end Markers
end ConjectureLab.Collatz
