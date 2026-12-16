module

public import ConjectureLab.CollatzExcursionClip
public import ConjectureLab.CollatzExcursionLifts
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A located bound transfers to sparse words of arbitrary height

The input is a uniform count in intervals of a fixed size. No count
averaged over the interval location is used. Clipping contributes a
profile-dependent translation and all terminal lifts.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Excursion

open Finset Octave

variable {M : ℕ → ℕ} {k b t Y C x s : ℕ}

/-- The interval [s,s+Y) is indexed by the offset from its lower end. -/
noncomputable def located (M : ℕ → ℕ) (k b Y s : ℕ) : Finset ℕ := by
  classical
  exact (range Y).filter fun x => ∃ T, under M T b ∧
    (∀ i ≤ b, M i ≤ T i+k) ∧ cylinder T b (x+s)

noncomputable def accepted (M : ℕ → ℕ) (k b t Y s : ℕ) : Finset ℕ := by
  classical
  exact (range Y).filter fun x => ∃ T, under M T b ∧
    highs (shape M T k b) ≤ t ∧ cylinder T b (x+s)

noncomputable def fibre (M : ℕ → ℕ) (k b Y s : ℕ) (w : List ℕ) : Finset ℕ := by
  classical
  exact (range Y).filter fun x => ∃ T, under M T b ∧
    shape M T k b = w ∧ cylinder T b (x+s)

theorem located_iff :
    x ∈ located M k b Y s ↔ x < Y ∧ ∃ Z U, Run Z U ∧ Z 0 = x+s ∧
      ∀ i ≤ b, U i ≤ M i ∧ M i ≤ U i+k := by
  classical
  unfold located
  rw [mem_filter,mem_range]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨T,v,h,c⟩
    obtain ⟨Z,U,r,e,f⟩ := (cylinder_iff v.1).mp c
    exact ⟨Z,U,r,e,fun i hi => by rw [← f i hi]; exact ⟨v.2 i hi,h i hi⟩⟩
  rintro ⟨Z,U,r,e,h⟩
  refine ⟨U,⟨⟨r.zero,fun _ _ => r.inc (Nat.lt_succ_self _)⟩,fun i hi => (h i hi).1⟩,
    fun i hi => (h i hi).2,?_⟩
  rw [← e]
  exact run_cylinder r b

theorem fibre_bound (a : Schedule M k b) (c : ∀ d, (located M k b Y d).card ≤ C)
    (s : ℕ) (w : List ℕ) :
    (fibre M k b Y s w).card ≤ 2^terminal 0 w*C := by
  classical
  by_cases f : (fibre M k b Y s w).Nonempty
  · obtain ⟨x,h⟩ := f
    obtain ⟨_,T,v,u,_⟩ := mem_filter.mp h
    have last : terminal 0 w = excess M T k b := by
      rw [← u]; exact (shape_legal a v).2
    obtain ⟨q,z⟩ := translate a T
    let F := fun j => located M k b Y (s+(q+j*2^(T b+1)))
    have cov : fibre M k b Y s w ⊆ (range (2^excess M T k b)).biUnion F := by
      intro y hy
      obtain ⟨m,U,r,g,p⟩ := mem_filter.mp hy
      obtain ⟨j,l,d⟩ := z U r (u.trans g.symm) _ p
      obtain ⟨v₁,v₂⟩ := legal a r
      refine mem_biUnion.mpr ⟨j,mem_range.mpr l,?_⟩
      rw [Nat.add_assoc] at d
      exact mem_filter.mpr ⟨m,clipped M U k,v₁,v₂,d⟩
    have d := (card_le_card cov).trans (card_biUnion_le_card_mul _ F C (fun _ _ => c _))
    rwa [card_range,← last] at d
  rw [not_nonempty_iff_eq_empty.mp f,card_empty]
  exact Nat.zero_le _

theorem transfer (a : Schedule M k b) (c : ∀ d, (located M k b Y d).card ≤ C)
    (s t : ℕ) :
    (accepted M k b t Y s).card ≤
      (∑ w ∈ sparse 0 t (slice (permit M) 0 b), 2^terminal 0 w)*C := by
  classical
  have cov : accepted M k b t Y s ⊆
      (sparse 0 t (slice (permit M) 0 b)).biUnion (fibre M k b Y s) := by
    intro x h
    obtain ⟨l,T,u,v,d⟩ := mem_filter.mp h
    exact mem_biUnion.mpr ⟨shape M T k b,mem_filter.mpr ⟨(shape_legal a u).1,v⟩,
      mem_filter.mpr ⟨l,T,u,rfl,d⟩⟩
  rw [sum_mul]
  exact ((card_le_card cov).trans card_biUnion_le).trans
    (sum_le_sum fun w _ => fibre_bound a c s w)

theorem sparse_transfer (a : Schedule M k b)
    (c : ∀ d, (located M k b Y d).card ≤ C) (s t : ℕ)
    {z : ℝ} (l : 0 ≤ z) (u : 4*z < 1) :
    (1-4*z)*z^t*(accepted M k b t Y s).card ≤
      ratio z^(slice (permit M) 0 b).sum*C := by
  have d := transfer a c s t
  have p : ((accepted M k b t Y s).card:ℝ) ≤
      (∑ w ∈ sparse 0 t (slice (permit M) 0 b), (2:ℝ)^terminal 0 w)*C := by
    exact_mod_cast d
  have h := sparse_lifts l u (permitted a le_rfl).1 t
  have e : 0 ≤ 1-4*z := by linarith only [u]
  have f := mul_le_mul_of_nonneg_left p (show 0 ≤ (1-4*z)*z^t by positivity)
  rw [← mul_assoc ((1-4*z)*z^t)] at f
  exact f.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))

end ConjectureLab.Collatz.Returns.Excursion
