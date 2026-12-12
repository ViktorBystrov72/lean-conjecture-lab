module

public import ConjectureLab.Orourke.RemoteIntervals

/-!
# Material cubes, their parents and the count of children
-/

@[expose] public section

namespace OrourkeSofa.Remote

open Set

noncomputable section

def side (k : Fin 3) : ℕ := if k = 0 then 6 else 1
abbrev Index (n : ℕ) := (k : Fin 3) → Fin (side k * n)

lemma side_pos (k : Fin 3) : 0 < side k := by unfold side; split <;> decide

lemma index_card (n : ℕ) : Nat.card (Index n) = 6 * n^3 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_pi, Fin.prod_univ_three]
  simp [side]
  ring

lemma in_box (p : P) : p ∈ box ↔ ∀ k, 0 ≤ p k ∧ p k ≤ (side k : ℝ) := by
  constructor
  · rintro ⟨x,y,z⟩ k
    fin_cases k <;> norm_num [side] <;> assumption
  · intro h
    exact ⟨by simpa [side] using h 0, by simpa [side] using h 1, by simpa [side] using h 2⟩

variable {n : ℕ}

/-- The same indices are used at denominators n and n+4. -/
def bottom (d : ℕ) (i : Index n) : P := fun k => leftEnd d (i k)
def topEnd (d : ℕ) (i : Index n) : P := fun k => rightEnd d (i k)
def cubeAt (d : ℕ) (i : Index n) := Icc (bottom d i) (topEnd d i)
def siteAt (i : Index n) : P := fun k => middle n (i k)

lemma cube_marked (i : Index n) : siteAt i ∈ cubeAt n i :=
  ⟨fun k => (ends n (i k)).1,fun k => (ends n (i k)).2⟩

lemma cube_radius (i : Index n) {p : P} (hp : p ∈ cubeAt n i) : Near p (siteAt i) (step n/2) :=
  fun k => middle_bound (i:=(i k).val) (hp.1 k) (hp.2 k)

lemma side_rescale (hn : 0 < n) (k : Fin 3) :
    ((side k * n : ℕ) : ℝ) / n = (side k : ℝ) := by
  have h : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [Nat.cast_mul, mul_div_cancel_right₀ _ h.ne']

lemma cube_cover (hn : 0 < n) (p : P) (hp : p ∈ box) : ∃ i : Index n, p ∈ cubeAt n i := by
  have hh (k : Fin 3) := (in_box p).mp hp k
  have possible (k : Fin 3) : ∃ j : Fin (side k * n),
      leftEnd n j ≤ p k ∧ p k ≤ rightEnd n j :=
    ends_cover hn (Nat.mul_pos (side_pos k) hn) (hh k).1 (by rw [side_rescale hn]; exact (hh k).2)
  choose i hi using possible
  exact ⟨i,fun k => (hi k).1, fun k => (hi k).2⟩

lemma cube_inside (hn : 0 < n) (i : Index n) : cubeAt n i ⊆ box := by
  intro p hp
  apply (in_box p).mpr
  intro k
  obtain ⟨h,h'⟩ := ends_bounded n (i k)
  rw [side_rescale hn] at h'
  exact ⟨h.trans (hp.1 k),(hp.2 k).trans h'⟩

def material (hn : 0 < n) : SolidGrid n (Index n) where
  cube := cubeAt n
  site := siteAt
  cover := cube_cover hn
  inside := cube_inside hn
  marked := cube_marked
  radius := fun i _ h => cube_radius i h
  compact := fun _ => isCompact_Icc
  path := fun i => (convex_Icc _ _).isPathConnected ⟨_,cube_marked i⟩

def parent (i : Index (2*n)) : Index n := fun k =>
  ⟨(i k).val/2,parent_index (by ring) (i k)⟩

lemma cube_parent (i : Index (2*n)) : cubeAt (2*n) i ⊆ cubeAt n (parent i) :=
  fun _ hp => ⟨fun k => (ends_parent (i k) n).1.trans (hp.1 k),
    fun k => (hp.2 k).trans (ends_parent (i k) n).2.1⟩

lemma site_parent (i : Index (2*n)) : Near (siteAt (parent i)) (siteAt i) (step (2*n)/2) :=
  fun k => (ends_parent (i k) n).2.2

def remainder (i : Index (2*n)) : Fin 3 → Fin 2 :=
  fun k => ⟨(i k).val%2, Nat.mod_lt _ (by decide)⟩

lemma parent_count (S : Set (Index (2*n))) : S.ncard ≤ 8 * (parent '' S).ncard := by
  let H := (parent '' S) ×ˢ (univ : Set (Fin 3 → Fin 2))
  have inj : Function.Injective (fun i : Index (2*n) => (parent i,remainder i)) := by
    intro i j he
    have h := congr_arg Prod.fst he
    have g := congr_arg Prod.snd he
    funext k
    apply Fin.ext
    have h₁ : (i k).val/2 = (j k).val/2 := congr_arg Fin.val (congr_fun h k)
    have h₂ : (i k).val%2 = (j k).val%2 := congr_arg Fin.val (congr_fun g k)
    omega
  have h : S.ncard ≤ H.ncard := ncard_le_ncard_of_injOn _
    (fun i hi => ⟨mem_image_of_mem parent hi,mem_univ _⟩) inj.injOn
  simpa [H,ncard_prod,ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fun,Nat.mul_comm] using h

end
end OrourkeSofa.Remote
