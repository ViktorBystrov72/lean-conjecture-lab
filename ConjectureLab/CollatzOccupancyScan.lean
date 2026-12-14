module

public import ConjectureLab.CollatzOccupancySamples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A finite test using forward images alone

At a strict weight threshold 1/N, every start in the
fiber of a relevant image is below N. Retain its least
member exactly when the fiber contains no even member.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Occupancy

noncomputable section

open Finset Filter Descent Real

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M H : ℕ} {S : Finset ℕ}
variable {δ K : ℝ}

open Partners

def valid (d N x : ℕ) : Bool := decide (0 < x ∧ orbit grow d x < 3^d*N ∧
  ∀ z ∈ range N, orbit grow d z = orbit grow d x → (x ≤ z ∧ ¬2 ∣ z))

def scan (d N : ℕ) := (range N).filter fun x => valid d N x

theorem fiber_lt (h : orbit grow d x < 3^d*M)
    (e : orbit grow d z = orbit grow d x) : z < M :=
  Nat.lt_of_mul_lt_mul_left ((grow_lower z d).trans_lt (e.trans_lt h))

theorem scan_iff : x ∈ scan d M ↔ OddMass.Leader d x ∧ orbit grow d x < 3^d*M := by
  rw [scan,mem_filter,valid,decide_eq_true_eq]
  constructor
  · rintro ⟨_,p,h,t⟩
    have full (z : ℕ) (e : orbit grow d z = orbit grow d x) :=
      t z (mem_range.mpr (fiber_lt h e)) e
    refine ⟨⟨p,?_,fun z e => (full z e).1⟩,h⟩
    rintro ⟨y,e⟩
    have b := (full (2^1*y) (by rw [grow_scale,e])).2
    exact b ⟨y,by rw [pow_one]⟩
  rintro ⟨t,h⟩
  refine ⟨mem_range.mpr (fiber_lt h rfl),t.pos,h,fun z _ e => ⟨t.least z e,?_⟩⟩
  rintro ⟨y,rfl⟩
  apply t.fast
  exact ⟨y, e.symm.trans (by simpa only [pow_one] using grow_scale d 1 y)⟩

theorem threshold_iff (p : 0 < x) (m : 0 < M) :
    1/(M:ℝ) < OddMass.weight d x ↔ orbit grow d x < 3^d*M := by
  have a : 0 < orbit grow d x := (Nat.mul_pos (by positivity) p).trans_le (grow_lower x d)
  rw [OddMass.weight_eq,div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast Iff.rfl

theorem scan_eq (m : 0 < M) (l : M ≤ 2^d) :
    scan d M = OddMass.sources d (1/(M:ℝ)) := by
  ext x
  rw [scan_iff,OddMass.mem_sources]
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a.active ((fiber_lt h rfl).trans_le l),(threshold_iff a.pos m).mpr h⟩
  rintro ⟨⟨y,t⟩,h⟩
  exact ⟨t.leader,(threshold_iff t.leader.pos m).mp h⟩

end
end Occupancy
end ConjectureLab.Collatz
