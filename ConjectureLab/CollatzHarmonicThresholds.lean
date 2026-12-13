module

public import ConjectureLab.CollatzHarmonicUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Finite sets above a fixed threshold

Once 2^d reaches the reciprocal threshold, each start above
the threshold at any later depth was already present at depth
d. The sets of starts are then nested.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace OddMass
open Finset

noncomputable section

open SlopeLaw InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

variable {c : ℝ}

open Classical in
def large (d : ℕ) (c : ℝ) := (block d).filter fun y => c < best y d / (y:ℝ)

def sources (d : ℕ) (c : ℝ) := (large d c).image (source d)

theorem sources_card (d : ℕ) (c : ℝ) : (sources d c).card = (large d c).card := by
  classical
  apply card_image_of_injOn
  exact (source_inj d).mono (filter_subset _ _)

theorem mem_sources :
    x ∈ sources d c ↔ Active d x ∧ c < weight d x := by
  classical
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨m,b⟩ := mem_filter.mp hy
    have p := source_chosen m
    exact ⟨⟨y,p⟩,by rw [p.weight_eq]; exact b⟩
  · rintro ⟨⟨y,p⟩,b⟩
    rw [p.weight_eq] at b
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨p.mem,b⟩,(source_chosen p.mem).start p⟩

theorem sources_small (h : 1/(2:ℝ)^k ≤ c) (m : x ∈ sources d c) : x < 2^k := by
  obtain ⟨⟨y,a⟩,b⟩ := mem_sources.mp m
  by_contra! l
  have r : (2:ℝ)^k ≤ x := by exact_mod_cast l
  exact b.not_ge ((weight_le a.leader.pos d).trans
    ((one_div_le_one_div_of_le (by positivity) r).trans h))

theorem sources_later (h : 1/(2:ℝ)^k ≤ c) (l : k ≤ d) (e : d ≤ n) :
    sources n c ⊆ sources d c := by
  intro x hx
  have b := (sources_small h hx).trans_le (Nat.pow_le_pow_right (by decide) l)
  obtain ⟨⟨y,p⟩,r⟩ := mem_sources.mp hx
  exact mem_sources.mpr ⟨(p.leader.earlier e).active b,
    r.trans_le ((weight_strict p.leader.pos).antitone e)⟩

theorem count_later (h : 1/(2:ℝ)^k ≤ c) (l : k ≤ d) (e : d ≤ n) :
    (large n c).card ≤ (large d c).card := by
  rw [← sources_card,← sources_card]
  exact card_le_card (sources_later h l e)

theorem threshold_exists (p : 0 < c) : ∃ k : ℕ, 1/(2:ℝ)^k ≤ c := by
  obtain ⟨k,h⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).eventually (gt_mem_nhds p)).exists
  exact ⟨k,by simpa only [div_pow,one_pow] using h.le⟩

end
end OddMass
end ConjectureLab.Collatz
