module

public import ConjectureLab.CollatzPeakLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The exact superlevel sets at infinity

Above a fixed positive threshold, only finitely many origins can
occur. All bounded chains and all rays with smaller limiting weight
eventually disappear. Every ray at equality stays strictly above.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Peaks

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

open Midpoints Periods

variable {H : ℕ} {A : Finset ℕ}

variable {α : ℝ}

theorem fixed_root (x : ℕ) (α : ℝ) :
    ∃ M, ∀ y ≥ M, 0 < y → root y = x → α ≤ normalized y →
      Ray x ∧ α ≤ survival x := by
  by_cases px : 0 < x
  · by_cases r : Ray x
    · by_cases e : α ≤ survival x
      · exact ⟨0,fun _ _ _ _ _ => ⟨r,e⟩⟩
      obtain ⟨i,b⟩ := eventually_atTop.mp (r.limit.eventually (gt_mem_nhds (lt_of_not_ge e)))
      obtain ⟨M,c⟩ := late_time x i
      refine ⟨M,fun y hy py z g => ?_⟩
      have f := read py
      rw [z] at f
      have j := b _ (c _ hy _ f)
      rw [f] at j
      exact (j.not_ge g).elim
    obtain ⟨i,b⟩ := chain_ends px r
    obtain ⟨M,c⟩ := late_time x i
    refine ⟨M,fun y hy py z _ => ?_⟩
    have f := read py
    rw [z] at f
    exact ((b y py z).not_ge (c _ hy _ f)).elim
  exact ⟨0,fun _ _ py z _ => (px (z ▸ root_pos py)).elim⟩

theorem threshold_cut (a : 0 < α) :
    ∃ M, ∀ y ≥ M, α ≤ normalized y → Ray (root y) ∧ α ≤ survival (root y) := by
  obtain ⟨B,h⟩ := exists_nat_gt (1/α)
  have g := (div_lt_iff₀ a).mp h
  choose m hm using fun x => fixed_root x α
  refine ⟨(range (B+1)).sup m + 1,fun y hy e => ?_⟩
  have py : 0 < y := by omega
  have l := high_root py (g.le.trans (mul_le_mul_of_nonneg_left e (by positivity)))
  have t : m (root y) ≤ (range (B+1)).sup m :=
    le_sup (f := m) (mem_range.mpr (by omega))
  exact hm _ _ (by omega) py rfl e

def rays (α : ℝ) := {x | Ray x ∧ α ≤ survival x}

def traces (α : ℝ) := {y | ∃ x ∈ rays α, ∃ i, orbit shortcut i x = y}

theorem rays_finite (a : 0 < α) : (rays α).Finite := by
  obtain ⟨B,h⟩ := exists_nat_gt (1/α)
  refine (finite_toSet (range B)).subset ?_
  rintro x ⟨_,e⟩
  have l := (div_lt_iff₀ a).mp h
  exact mem_range.mpr (outer_bound
    (l.le.trans (mul_le_mul_of_nonneg_left e (by positivity))) le_rfl)

theorem traces_strict (h : y ∈ traces α) : α < normalized y := by
  obtain ⟨x,⟨r,a⟩,i,rfl⟩ := h
  exact a.trans_lt (r.strict _)

theorem exact_levels (a : 0 < α) :
    ∃ M, ∀ y ≥ M, (α ≤ normalized y ↔ y ∈ traces α) ∧
      (α < normalized y ↔ y ∈ traces α) := by
  obtain ⟨M,h⟩ := threshold_cut a
  refine ⟨M+1,fun y hy => ?_⟩
  have f (e : α ≤ normalized y) : y ∈ traces α :=
    ⟨root y,h y (by omega) e,_,read (by omega : 0 < y)⟩
  exact ⟨⟨f,fun z => (traces_strict z).le⟩,fun z => f z.le,traces_strict⟩

end
end Peaks
end ConjectureLab.Collatz
