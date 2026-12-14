module

public import ConjectureLab.CollatzQueryPairs

/-!
# Matching starts to adjacent pairs in a fixed fibre

Both starts of a pair have a common target and the same labels. All
left endpoints are four modulo eight, so distinct pairs are disjoint.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

open Finset Partners Delays

variable {x y z k d i t : ℕ}

theorem pair_run : Fusion.Run 3 4 1 := by
  intro j h
  have e : j=0 ∨ j=1 := by omega
  rcases e with rfl|rfl <;> exact ⟨rfl,rfl⟩

theorem pair_card (k d y : ℕ) :
    (cylinder 3 0 4 0 k d y).card = cell 1 2 k d y := by
  rw [cylinder_card (by decide : 4 < 2^3)]
  rfl

theorem pair_member (h : z ∈ cylinder 3 0 4 0 k d y) :
    z%8 = 4 ∧ ∀ i ≤ 1, Path (3+k) (1+d) (z+i) y :=
  ⟨((cylinder_mem (by decide : 4 < 2^3)).mp h).1,
    fun _ a => cylinder_run (by decide) pair_run h a⟩

theorem match_finite {S T : Finset ℕ} (c : S.card ≤ T.card) :
    ∃ f : ℕ → ℕ, Set.InjOn f S ∧ ∀ x ∈ S, f x ∈ T := by
  have h : Fintype.card S ≤ Fintype.card T := by simpa using c
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  let f := fun x => if h : x ∈ S then (e ⟨x,h⟩).val else 0
  refine ⟨f,?_,fun x hx => by simp only [f,dite_eq_left hx]; exact (e ⟨x,hx⟩).property⟩
  intro x hx y hy eq
  change x ∈ S at hx
  change y ∈ S at hy
  simp only [f,dite_eq_left hx,dite_eq_left hy] at eq
  exact congrArg Subtype.val (e.injective (Subtype.ext eq))

theorem match_pairs (k d y : ℕ) :
    ∃ f : ℕ → ℕ, Set.InjOn f (fibre k (d+1) y) ∧ ∀ x ∈ fibre k (d+1) y,
      f x % 8 = 4 ∧ ∀ i ≤ 1, Path (k+11) (d+3) (f x+i) y := by
  have e : (fibre k (d+1) y).card ≤ (cylinder 3 0 4 0 (k+8) (d+2) y).card := by
    rw [pair_card]
    exact cell_capacity k d y
  obtain ⟨f,g,h⟩ := match_finite e
  refine ⟨f,g,fun x hx => ?_⟩
  rw [show k+11=3+(k+8) by omega,show d+3=1+(d+2) by omega]
  exact pair_member (h _ hx)

theorem match_power (j : ℕ) :
    ∃ z, z%8=4 ∧ ∀ i ≤ 1, Clock (z+i) (j+11) 2 := by
  have e : 0 < (cylinder 3 0 4 0 (j+6) 1 4).card := by
    rw [pair_card]
    exact (Nat.div_pos (by change 6 ≤ j+6; omega) (by decide)).trans_le
      (one_cell_bounds (by decide : ¬3 ∣ 4) 1 2 _).1
  obtain ⟨z,h⟩ := card_pos.mp e
  obtain ⟨c,g⟩ := pair_member h
  refine ⟨z,c,fun i a => ?_⟩
  rw [show j+11=3+(j+6)+2 by omega]
  exact first_visit.mp (mem.mpr (g i a))

theorem paired_translation (v : 2 < y) (p : Path k 1 x y) (q : Path (k+11) 3 z y) :
    Translation x z 11 2 := by
  have h := path_translation v p
  have g := path_translation v q
  refine ⟨h.reaches.symm.trans g.reaches,fun {t d} c => ?_⟩
  obtain ⟨u,j,a,rfl,rfl⟩ := (h.clocks (by omega)).mp c
  rw [add_assoc,add_assoc j]
  exact g.forward a

end ConjectureLab.Collatz.Census
