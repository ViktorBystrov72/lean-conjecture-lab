module

public import ConjectureLab.CollatzChoiceMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import ConjectureLab.CollatzCoreCounts

/-!
# Unbounded reachability and rays

Grow consistently shortest prefixes to arbitrarily large targets.
Finite branching leaves a child with the same property. The resulting
ray carries a uniform reciprocal cost by the packing estimate.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Choices
open Finset

def Ray (n : ℕ) (g : ℕ → ℕ) : Prop :=
  g 0 = n ∧ (∀ i, Allowed (g i) (g (i+1))) ∧ Function.Injective g

private def Extendible (n t x : ℕ) : Prop :=
  ∀ B : ℕ, ∃ y ≥ B, ∃ r, Walk r x y ∧ ∀ k, Walk k n y → t+r ≤ k

private theorem extendible_start {n : ℕ} (h : ¬ Safe n) : Extendible n 0 n := by
  classical
  intro B
  have path := (unsafe_iff n).mp h B
  unfold Visits at path
  exact ⟨B, le_rfl, Nat.find path, Nat.find_spec path, fun _ e => by
    rw [Nat.zero_add]; exact Nat.find_min' path e⟩

private theorem Extendible.next {n t x : ℕ} (h : Extendible n t x) :
    ∃ y, Allowed x y ∧ Extendible n (t+1) y := by
  by_contra! fail
  have stop (z : ℕ) : ∃ B, ∀ y ≥ B, ∀ r, Walk r z y → Allowed x z →
      ¬∀ k, Walk k n y → t+1+r ≤ k := by
    by_cases edge : Allowed x z
    · have block := fail z edge
      unfold Extendible at block
      push Not at block
      obtain ⟨B, hb⟩ := block
      refine ⟨B, fun y hy r p _ all => ?_⟩
      obtain ⟨k, pk, lt⟩ := hb y hy r p
      exact not_lt_of_ge (all k pk) lt
    exact ⟨0, fun _ _ _ _ e => (edge e).elim⟩
  obtain ⟨A, low⟩ := stop (x/2)
  obtain ⟨B, high⟩ := stop ((3*x+1)/2)
  obtain ⟨y, hy, r, p, bound⟩ := h (A+B+x+1)
  cases r with
  | zero => rw [Walk] at p; omega
  | succ r =>
    obtain ⟨z, edge, rest⟩ := p
    have b (k : ℕ) (pk : Walk k n y) : t+1+r ≤ k := by have := bound k pk; omega
    rcases edge with rfl | ⟨odd, rfl⟩
    · exact low y (by omega) r rest (.inl rfl) b
    · exact high y (by omega) r rest (.inr ⟨odd, rfl⟩) b

private theorem Extendible.shortest {n t x i : ℕ} (h : Extendible n t x)
    (path : Walk i n x) : t ≤ i := by
  obtain ⟨_, _, _, p, b⟩ := h 0
  exact Nat.le_of_add_le_add_right (b _ (path.append p))

theorem walk_prefix {g : ℕ → ℕ} (steps : ∀ i, Allowed (g i) (g (i+1))) (t : ℕ) :
    Walk t (g 0) (g t) := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih.append (t := 1) ⟨_, steps t, rfl⟩

theorem ray_iff (n : ℕ) : (∃ g, Ray n g) ↔ ¬ Safe n := by
  constructor
  · rintro ⟨g, rfl, steps, inj⟩ ⟨B, bound⟩
    have sub : (range (B+2)).image g ⊆ range (B+1) := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (Nat.lt_succ_of_le (bound _ ⟨_, walk_prefix steps i⟩))
    have bad := card_le_card sub
    rw [card_image_of_injective _ inj, card_range, card_range] at bad
    omega
  · intro h
    let W := fun t => {x // Extendible n t x}
    have child (t : ℕ) (x : W t) : ∃ y : W (t+1), Allowed x y := by
      obtain ⟨y, step, ext⟩ := x.property.next
      exact ⟨⟨y, ext⟩, step⟩
    let f : ∀ t, W t := Nat.rec (motive := W) ⟨n, extendible_start h⟩
      (fun t x => Classical.choose (child t x))
    let g := fun t => (f t).val
    have edges (t : ℕ) : Allowed (g t) (g (t+1)) := Classical.choose_spec (child t (f t))
    have minimal (s t : ℕ) (eq : g s = g t) : t ≤ s := by
      have p : Walk s n (g s) := walk_prefix edges s
      rw [eq] at p
      exact (f t).property.shortest p
    exact ⟨g, rfl, edges, fun {i j} e => le_antisymm (minimal _ _ e.symm) (minimal _ _ e)⟩

theorem Ray.packing {n : ℕ} {g : ℕ → ℕ} (h : Ray n g) :
    ∃ f, Packing (Set.range g) ∅ f := by
  let f := fun x => g (Function.invFun g x + 1)
  have eq (i : ℕ) : f (g i) = g (i+1) := by
    unfold f
    rw [Function.leftInverse_invFun h.2.2 i]
  refine ⟨f, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _
    exact ⟨_, (eq i).symm⟩
  · rintro _ ⟨i, rfl⟩ _
    rw [eq]
    exact .inl (h.2.1 i)
  · rintro _ ⟨⟨i, rfl⟩, _⟩ _ ⟨⟨j, rfl⟩, _⟩ e
    rw [eq, eq] at e
    exact congrArg g (Nat.succ.inj (h.2.2 e))

theorem Ray.mass {n : ℕ} {g : ℕ → ℕ} (h : Ray n g) {k : ℕ}
    (s : Finset ℕ) (lo : ∀ i ∈ s, 2^k ≤ g i) :
    ∑ i ∈ s, 1 / ((g i : ℝ)+1) ≤ tailCost k := by
  obtain ⟨_, pack⟩ := h.packing
  have sub : ↑(s.image g) ⊆ Set.range g := fun x hx => by
    obtain ⟨i, _, eq⟩ := mem_image.mp hx
    exact ⟨i, eq⟩
  have q := pack.cost (by simp) sub (k := k) (by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact lo i hi)
  rwa [sum_image (h.2.2.injOn)] at q


theorem Ray.eventually_large {n : ℕ} {g : ℕ → ℕ} (h : Ray n g) (B : ℕ) :
    ∃ j, ∀ i ≥ j, B ≤ g i := by
  let last := (range B).sup (Function.invFun g)
  refine ⟨last+1, fun i hi => ?_⟩
  by_contra! low
  have le : Function.invFun g (g i) ≤ last :=
    le_sup (f := Function.invFun g) (mem_range.mpr low)
  rw [Function.leftInverse_invFun h.2.2 i] at le
  omega

theorem Ray.shift {n : ℕ} {g : ℕ → ℕ} (h : Ray n g) (j : ℕ) :
    Ray (g j) (fun i => g (j+i)) :=
  ⟨rfl, fun i => h.2.1 (j+i), fun {_ _} eq => Nat.add_left_cancel (h.2.2 eq)⟩

/-- The tail of any ray can be made arbitrarily cheap, with cost
measured by the sum of reciprocals of the shifted vertex values. -/
theorem Ray.tail {n : ℕ} {g : ℕ → ℕ} (h : Ray n g) (k : ℕ) :
    ∃ y ≥ 2^k, ∃ f, Ray y f ∧
      ∀ t, ∑ i ∈ range t, 1 / ((f i : ℝ)+1) ≤ tailCost k := by
  obtain ⟨j, hi⟩ := h.eventually_large (2^k)
  exact ⟨g j, hi j le_rfl, _, h.shift j,
    fun t => (h.shift j).mass _ fun i _ => hi (j+i) (Nat.le_add_right _ _)⟩

end Choices
end ConjectureLab.Collatz
