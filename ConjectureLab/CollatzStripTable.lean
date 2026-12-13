module

public import ConjectureLab.CollatzStripRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# An explicit finite set of codes

The bounds on the binary and ternary exponents come from the strip
condition. The code table includes the starting point z itself and is
constructed without searching for any other orbit.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace PrefixForest
open Finset

noncomputable section

open Choices Partners Savings Frontier Markers Separation Tally

variable {p u x y z k a b r s t : ℕ}

variable {c : Code}

theorem Strip.dilation (h : Strip p u z) (s : 2^a*excess p u z < 2^p) : a < p-u := by
  obtain ⟨k,y,f⟩ := read_exists h.pos u
  have e : Read u (2^a*z) (a+k) y := ⟨by rw [grow_scale,f.1,pow_add,mul_assoc],f.2⟩
  have time := ((h.scale_iff a).mpr s).shorter e
  have num := oddSteps_le k z
  rw [(path_to_odd h.pos f.1 f.2).2] at num
  omega

theorem Code.Valid.limits (h : c.Valid p u z) (g : Strip p u z) :
    c.a < p-u ∧ c.count < p := by
  have s := h.2.2.1
  have b := ((g.scale_iff c.a).mpr s).height
  refine ⟨g.dilation s,?_⟩
  have lt := (Nat.le_of_dvd (Nat.succ_pos _) h.2.2.2).trans_lt b
  exact lt_of_not_ge (fun e => lt.not_ge (Nat.pow_le_pow_right (by decide) e))

def pair (a v : ℕ) : Finset Code := {⟨a,v+1,0⟩,⟨a,v,1⟩}

def pool (z p d : ℕ) : Finset Code :=
  (range d).image (fun i => ⟨i,0,0⟩) ∪
  (range p).biUnion (fun v => (row z d v).biUnion (fun i => pair i v))

theorem Code.Valid.in_pool (h : c.Valid p u z) (g : Strip p u z) :
    c ∈ pool z p (p-u) := by
  obtain ⟨la,lc⟩ := h.limits g
  have e := h.1
  have dv := h.2.2.2
  obtain ⟨a,b,j⟩ := c
  simp only [count] at la lc e dv
  rw [pool,mem_union]
  rcases Nat.eq_zero_or_pos (b+j) with eq|pos
  · have bj : b=0 := by omega
    have jj : j=0 := by omega
    exact .inl (mem_image.mpr ⟨a,mem_range.mpr la,by rw [bj,jj]⟩)
  · obtain ⟨v,ev⟩ : ∃ v, b+j=v+1 := ⟨b+j-1,by omega⟩
    rw [ev] at dv
    right
    refine mem_biUnion.mpr ⟨v,mem_range.mpr (by omega),mem_biUnion.mpr
      ⟨a,mem_filter.mpr ⟨mem_range.mpr la,dv⟩,?_⟩⟩
    simp [pair]
    omega

instance Code.decideValid (c : Code) (p u z : ℕ) : Decidable (c.Valid p u z) := by
  unfold Valid
  infer_instance

def codes (p u z : ℕ) := (pool z p (p-u)).filter (fun c => c.Valid p u z)
def tree (p u z : ℕ) := (codes p u z).image (fun c => c.value z)

theorem code_iff (g : Strip p u z) : c ∈ codes p u z ↔ c.Valid p u z :=
  ⟨fun m => (mem_filter.mp m).2,fun h => mem_filter.mpr ⟨h.in_pool g,h⟩⟩

theorem tree_iff (g : Strip p u z) : x ∈ tree p u z ↔ ∃ t, Trail p u x t z := by
  rw [tree,mem_image]
  constructor
  · rintro ⟨c,m,rfl⟩
    have h := (code_iff g).mp m
    exact ⟨_,(h.trace h.at_value g).1⟩
  · rintro ⟨t,f⟩
    obtain ⟨c,h,q,_⟩ := f.encode
    exact ⟨c,(code_iff g).mpr h,q.value_eq h⟩

theorem Sink.tree_card (g : Sink p u z) : (tree p u z).card = (codes p u z).card := by
  apply card_image_of_injOn
  intro c m d n e
  have f := (code_iff g.member).mp m
  have h := (code_iff g.member).mp n
  change Code.value c z = Code.value d z at e
  exact Code.same f f.at_value h (by rw [e]; exact h.at_value) g

end
end PrefixForest
end ConjectureLab.Collatz
