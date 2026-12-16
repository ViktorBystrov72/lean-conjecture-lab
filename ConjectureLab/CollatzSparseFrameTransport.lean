module

public import ConjectureLab.CollatzSparseFrameRows
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Original rational weights and the distinguished subspace

We take the minimum over three row bases in the original n variables.
For any allowed systems this gives precisely the corresponding weight
on the hyperplane. Thus the disjoint equations follow for every
rational optimizer of (2.21), with no additional structural premise.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Frames

open Module Finset

noncomputable section

variable {n : ℕ} {w : Triple n} {o : Fin n} {S : Systems n}
  {L : Layout (Fin (n+1))} {V T : Submodule ℚ (Fin n → ℚ)}

def rowsAt (S : Systems n) := triple S.arch S.threeAdic S.twoAdic
def weightsAt (w : Triple n) := triple w.arch w.threeAdic w.twoAdic

def Matches (S : Systems n) (w : Triple n) (L : Layout (Fin (n+1))) : Prop :=
  ∀ v, Nonempty (Label (rowsAt S v) (weightsAt w v) (L v))

theorem match_systems (S : Systems n) (o : Fin n) (w : Triple n)
    (a : (∑ i, w.arch i)=0) (b : (∑ i, w.threeAdic i)=0) (c : (∑ i, w.twoAdic i)=0) :
    ∃ L, Matches S w L := by
  obtain ⟨A,ha⟩ := label o S.atArch a
  obtain ⟨B,hb⟩ := label o S.atThree b
  obtain ⟨C,hc⟩ := label o S.atTwo c
  refine ⟨triple A B C,?_⟩
  intro v
  fin_cases v
  · exact ha
  · exact hb
  exact hc

def rawScores (S : Systems n) (w : Triple n) (V : Submodule ℚ (Fin n → ℚ)) : Set ℝ :=
  {a | ∃ I : Fin 3 → Finset (Fin n), (∀ v, RowBasis V (rowsAt S v) (I v)) ∧
    (∑ v, ∑ i ∈ I v, weightsAt w v i) = a}

def rawWeight (S : Systems n) (w : Triple n) (V : Submodule ℚ (Fin n → ℚ)) :=
  sInf (rawScores S w V)

def rawSlope (S : Systems n) (w : Triple n) (V : Submodule ℚ (Fin n → ℚ)) :=
  rawWeight S w V / (↑(n-finrank ℚ V:ℕ):ℝ)

/-- The rational extremal characterization in Evertse and Ferretti (2.21). -/
structure Maximizer (S : Systems n) (w : Triple n) (T : Submodule ℚ (Fin n → ℚ)) :
    Prop where
  proper : finrank ℚ T < n
  greatest : ∀ V : Submodule ℚ (Fin n → ℚ), finrank ℚ V < n → rawSlope S w V ≤ rawSlope S w T
  least : ∀ V : Submodule ℚ (Fin n → ℚ), finrank ℚ V < n → rawSlope S w V = rawSlope S w T →
    finrank ℚ T ≤ finrank ℚ V

theorem Matches.scores (h : Matches S w L) (V : Submodule ℚ (Fin n → ℚ)) :
    Frames.scores L (raiseSpace V)=rawScores S w V := by
  let l (v : Fin 3) := Classical.choice (h v)
  ext a
  constructor
  · rintro ⟨J,b,e⟩
    choose I j using fun v => (l v).retrieve (b v).2
    refine ⟨I,fun v => (l v).basis_iff.mp (by rw [j]; exact b v),?_⟩
    exact (sum_congr rfl (fun v _ =>
      ((l v).sum_weights (I v)).symm.trans (by rw [j]))).trans e
  rintro ⟨I,b,e⟩
  exact ⟨fun v => (l v).lift (I v),fun v => (l v).basis_iff.mpr (b v),
    (sum_congr rfl (fun v _ => (l v).sum_weights (I v))).trans e⟩

theorem Matches.weight (h : Matches S w L) (V : Submodule ℚ (Fin n → ℚ)) :
    Frames.weight L (raiseSpace V) = rawWeight S w V :=
  congrArg sInf (h.scores V)

theorem Matches.slope (h : Matches S w L) (V : Submodule ℚ (Fin n → ℚ)) :
    Frames.slope L (raiseSpace V) = rawSlope S w V := by
  rw [Frames.slope,codim,h.weight,raiseSpace_dim,rawSlope]

theorem Matches.pull (h : Matches S w L) {U : Submodule ℚ (Fin (n+1) → ℚ)}
    (b : Balanced U) :
    rawSlope S w (U.comap (embed n)) = Frames.slope L U := by
  rw [← h.slope,raiseSpace,Submodule.map_comap_eq_of_le b.range_embed]

theorem Matches.distinguished (h : Matches S w L) (m : Maximizer S w T) :
    Distinguished L (raiseSpace T) := by
  refine ⟨raiseSpace_balanced T,by rw [raiseSpace_dim]; exact m.proper,?_,?_⟩
  · intro W b p
    rw [h.slope,← h.pull b]
    exact m.greatest _ (by rw [b.comap_dim]; exact p)
  intro W b p e
  rw [h.slope,← h.pull b] at e
  rw [raiseSpace_dim,← b.comap_dim]
  exact m.least _ (by rw [b.comap_dim]; exact p) e

theorem Matches.maximizer (h : Matches S w L) {U : Submodule ℚ (Fin (n+1) → ℚ)}
    (a : Distinguished L U) : Maximizer S w (U.comap (embed n)) := by
  refine ⟨by rw [a.balanced.comap_dim]; exact a.proper,?_,?_⟩
  · intro W p
    rw [← h.slope,h.pull a.balanced]
    exact a.greatest _ (raiseSpace_balanced W) (by rwa [raiseSpace_dim])
  intro W p e
  rw [← h.slope,h.pull a.balanced] at e
  rw [a.balanced.comap_dim,← raiseSpace_dim W]
  exact a.least _ (raiseSpace_balanced W) (by rwa [raiseSpace_dim]) e

theorem Matches.unique (h : Matches S w L) (a : Maximizer S w T) (b : Maximizer S w V) :
    T=V := by
  have e := congrArg (fun U : Submodule ℚ (Fin (n+1) → ℚ) => U.comap (embed n))
    ((h.distinguished a).unique (h.distinguished b))
  simpa only [raiseSpace,Submodule.comap_map_eq_of_injective (embed_injective n)] using e

theorem Matches.disjoint (h : Matches S w L) (a : Maximizer S w T) :
    ∃ B : Finset (Finset (Fin n)), B.card=n-finrank ℚ T ∧
      (∀ I ∈ B, I.Nonempty) ∧ (∀ I ∈ B, ∀ J ∈ B, I≠J → Disjoint I J) ∧
      ∀ x, x∈T ↔ ∀ I ∈ B, (∑ i ∈ I, x i)=0 := by
  have e := (h.distinguished a).disjoint
  have q : (raiseSpace T).comap (embed n)=T := Submodule.comap_map_eq_of_injective (embed_injective n) T
  rwa [q] at e

theorem Matches.structured (h : Matches S w L) (a : Maximizer S w T) : Structured T := by
  simpa only [raiseSpace,Submodule.comap_map_eq_of_injective (embed_injective n)] using
    (h.distinguished a).structured

theorem optimizer (S : Systems n) (norm : HeightGrid.Normalized o w) :
    ∃! T, Maximizer S w T := by
  obtain ⟨L,h⟩ := match_systems S o w norm.1 norm.2.1 norm.2.2.1
  obtain ⟨_,_,_,_,a⟩ := distinguished L (Nat.zero_lt_of_lt o.isLt)
  exact ⟨_,h.maximizer a,fun _ b => h.unique b (h.maximizer a)⟩

theorem Maximizer.disjoint (a : Maximizer S w T) (norm : HeightGrid.Normalized o w) :
    ∃ B : Finset (Finset (Fin n)), B.card=n-finrank ℚ T ∧
      (∀ I ∈ B, I.Nonempty) ∧ (∀ I ∈ B, ∀ J ∈ B, I≠J → Disjoint I J) ∧
      ∀ x, x∈T ↔ ∀ I ∈ B, (∑ i ∈ I, x i)=0 := by
  obtain ⟨L,h⟩ := match_systems S o w norm.1 norm.2.1 norm.2.2.1
  exact h.disjoint a

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Frames
