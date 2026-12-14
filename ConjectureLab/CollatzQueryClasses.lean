module

public import ConjectureLab.CollatzQueryCohorts

/-!
# Every modulus in every sufficiently late layer

Slide the left endpoint within a slightly longer interval. No condition
on the prime divisors of the modulus is needed.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

noncomputable section

open Finset

variable {M L D r x : ℕ} {S : Finset ℕ}

def offset (M r x : ℕ) := (M-x%M+r)%M

theorem offset_spec (p : 0 < M) (r x : ℕ) :
    offset M r x < M ∧ x+offset M r x ≡ r [MOD M] := by
  have a := Nat.mod_lt x p
  refine ⟨Nat.mod_lt _ p,?_⟩
  have e := (Nat.mod_modEq x M).symm.add (Nat.mod_modEq (M-x%M+r) M)
  rw [← add_assoc,Nat.add_sub_of_le a.le] at e
  exact e.trans (by simp [Nat.ModEq])

theorem align (p : 0 < M) (r : ℕ) (w : Apart (L+(M-1)) S)
    {P : ℕ → Prop} (f : ∀ x ∈ S, ∀ i ≤ L+(M-1), P (x+i)) :
    ∃ T : Finset ℕ, T.card = S.card ∧ Apart L T ∧ ∀ x ∈ T,
      x ≡ r [MOD M] ∧ ∀ i ≤ L, P (x+i) := by
  let g := fun x => x+offset M r x
  have a (x) := (offset_spec p r x).1
  have inj : Set.InjOn g S := by
    intro x hx y hy e
    exact w x hx y hy _ (by have := a x; omega) _ (by have := a y; omega) e
  refine ⟨S.image g,card_image_of_injOn inj,?_,?_⟩
  · intro X hX Y hY i u j v e
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hX
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hY
    unfold g at e
    rw [add_assoc,add_assoc y] at e
    exact congrArg g (w x hx y hy (offset M r x+i) (by have := a x; omega)
      (offset M r y+j) (by have := a y; omega) e)
  intro X hX
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hX
  refine ⟨(offset_spec p r x).2,fun i hi => ?_⟩
  unfold g
  rw [add_assoc]
  exact f _ hx _ (by have := a x; omega)

theorem class_fraction (p : 0 < M) (r L D : ℕ) (h : lag (L+(M-1)) ≤ D) :
    ∃ S : Finset ℕ, (layer D).card ≤ 2^lag (L+(M-1)) * S.card ∧
      Apart L S ∧ ∀ x ∈ S, x ≡ r [MOD M] ∧ ∀ i ≤ L, x+i ∈ layer D := by
  obtain ⟨S,c,w,f⟩ := interval_fraction _ _ h
  obtain ⟨T,e,a,g⟩ := align p r w (P := fun x => x ∈ layer D) f
  exact ⟨T,by rwa [e],a,g⟩

theorem class_count (p : 0 < M) (r D : ℕ) (h : lag (M-1) ≤ D) :
    (layer D).card ≤ 2^lag (M-1) *
      ((layer D).filter fun x => x ≡ r [MOD M]).card := by
  obtain ⟨S,c,_,f⟩ := class_fraction p r 0 D (by simpa using h)
  rw [zero_add] at c
  refine c.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro x hx
  exact mem_filter.mpr ⟨(f x hx).2 0 le_rfl,(f x hx).1⟩

theorem layer_packing (w : Apart L S) (f : ∀ x ∈ S, ∀ i ≤ L, x+i ∈ layer D) :
    S.card*(L+1) ≤ (layer D).card := by
  rw [← card_range (L+1),← card_product]
  apply card_le_card_of_injOn fun p => p.1+p.2
  · intro p hp
    obtain ⟨a,b⟩ := mem_product.mp hp
    exact f _ a _ (Nat.le_of_lt_succ (mem_range.mp b))
  intro p hp q hq e
  obtain ⟨a,b⟩ := mem_product.mp hp
  obtain ⟨c,d⟩ := mem_product.mp hq
  change p.1+p.2 = q.1+q.2 at e
  have t := w _ a _ c _ (Nat.le_of_lt_succ (mem_range.mp b))
    _ (Nat.le_of_lt_succ (mem_range.mp d)) e
  exact Prod.ext t (Nat.add_left_cancel (show p.1+p.2 = p.1+q.2 by rw [e,t]))

theorem layer_growth (L D : ℕ) :
    (layer D).card*(L+1) ≤ (layer (D+lag L)).card := by
  obtain ⟨S,c,w,f⟩ := layer_intervals L D
  exact (Nat.mul_le_mul_right _ c).trans (layer_packing w f)

end
end ConjectureLab.Collatz.Census
