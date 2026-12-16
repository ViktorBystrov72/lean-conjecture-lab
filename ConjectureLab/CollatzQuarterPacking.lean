module

public import ConjectureLab.CollatzQuarterLinks
import Mathlib.Tactic.Linarith

/-!
# Optimal restarts on a fixed grid

A forbidden pair needs a cut between its endpoints. Greedy cuts admit an
equally long list of disjoint obstructions. The same argument works for
one-sided anchors and for arbitrary common centers.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Quarter

open Finset

variable {R : ℕ → ℕ → Prop} {n s u a i j k l : ℕ}

/-- Half-open ranges of grid indices. -/
def Clean (R : ℕ → ℕ → Prop) (s n : ℕ) :=
  ∀ i j, s ≤ i → i < j → j < n → ¬R i j

/-- A partition of [s,n) with k internal cuts. -/
inductive Plan (R : ℕ → ℕ → Prop) (n : ℕ) : ℕ → ℕ → Prop where
  | done {s : ℕ} (ok : Clean R s n) : Plan R n s 0
  | cut {s j k : ℕ} (l : s < j) (r : j < n) (ok : Clean R s j)
    (tail : Plan R n j k) : Plan R n s (k+1)

/-- Pair intervals (i,j] are disjoint, so any feasible partition
needs at least one different cut for each. -/
inductive Packing (R : ℕ → ℕ → Prop) (n : ℕ) : ℕ → ℕ → Prop where
  | nil {s : ℕ} : Packing R n s 0
  | add {s i j k : ℕ} (l : s ≤ i) (m : i < j) (r : j < n) (bad : R i j)
    (tail : Packing R n j k) : Packing R n s (k+1)

/-- The new phase starts exactly at the first right endpoint that
would make the current phase infeasible. -/
inductive Greedy (R : ℕ → ℕ → Prop) (n : ℕ) : ℕ → ℕ → Prop where
  | done {s : ℕ} (ok : Clean R s n) : Greedy R n s 0
  | cut {s i j k : ℕ} (l : s ≤ i) (m : i < j) (r : j < n)
    (ok : Clean R s j) (bad : R i j) (tail : Greedy R n j k) : Greedy R n s (k+1)

theorem Packing.lower (w : Packing R n s k) (p : Plan R n u l) (h : u ≤ s) :
    k ≤ l := by
  induction p generalizing s k with
  | done ok =>
    cases w with
    | nil => exact le_rfl
    | add a b c d _ => exact (ok _ _ (h.trans a) b c d).elim
  | @cut u j l _ _ ok _ ih =>
    cases w with
    | nil => exact Nat.zero_le _
    | @add _ i b v low lt r e tail =>
      have g : j ≤ b := le_of_not_gt fun t => ok i b (h.trans low) lt t e
      exact Nat.succ_le_succ (ih tail g)

theorem Greedy.certificate (g : Greedy R n s k) : Plan R n s k ∧ Packing R n s k := by
  induction g with
  | done ok => exact ⟨.done ok,.nil⟩
  | cut l m r ok b _ ih =>
    exact ⟨.cut (l.trans_lt m) r ok ih.1,.add l m r b ih.2⟩

theorem Greedy.minimum (g : Greedy R n s k) (p : Plan R n s l) : k ≤ l :=
  g.certificate.2.lower p le_rfl

theorem Greedy.maximum (g : Greedy R n s k) (p : Packing R n s l) : l ≤ k :=
  p.lower g.certificate.1 le_rfl

theorem greedy_exists (R : ℕ → ℕ → Prop) (n s : ℕ) : ∃ k, Greedy R n s k := by
  classical
  suffices aux : ∀ m s, n ≤ s+m → ∃ k, Greedy R n s k from aux n s (by omega)
  intro m
  induction m with
  | zero => exact fun s h => ⟨0,.done (fun i j _ _ _ => False.elim (by omega))⟩
  | succ m ih =>
    intro s le
    by_cases ok : Clean R s n
    · exact ⟨0,.done ok⟩
    have f : ∃ j, j < n ∧ ∃ i, s ≤ i ∧ i < j ∧ R i j := by
      unfold Clean at ok
      push Not at ok
      obtain ⟨i,j,l,u,r,b⟩ := ok
      exact ⟨j,r,i,l,u,b⟩
    obtain ⟨r,i,l,u,b⟩ := Nat.find_spec f
    obtain ⟨k,w⟩ := ih (Nat.find f) (by omega)
    refine ⟨k+1,.cut l u r ?_ b w⟩
    exact fun a j v q z bad => Nat.find_min f z ⟨by omega,a,v,q,bad⟩

variable {x : ℕ} {H : ℝ} {g : ℕ → ℕ}

noncomputable section

/-- Fixed, increasing sample dates g. A phase uses the level at its
first date as center. -/
def Anchored (x : ℕ) (g : ℕ → ℕ) (H : ℝ) (i j : ℕ) :=
  H*weight x (g j) < level x (g j)-level x (g i)

/-- A phase may use any real center. -/
def Free (x : ℕ) (g : ℕ → ℕ) (H : ℝ) (i j : ℕ) :=
  H*(weight x (g i)+weight x (g j)) < level x (g j)-level x (g i)

theorem anchored_iff (h : 0 ≤ H) (m : Monotone g) :
    Clean (Anchored x g H) s n ↔
      ∀ j, s ≤ j → j < n → Fits x (g j) H (level x (g s)) := by
  constructor
  · intro f j a b
    rw [Fits,abs_of_nonneg (sub_nonneg.mpr ((increasing x).monotone (m a)))]
    rcases a.eq_or_lt with rfl|l
    · rw [sub_self]
      exact mul_nonneg h (weight_pos _ _).le
    exact le_of_not_gt (f s j le_rfl l b)
  intro f i j l a b v
  have u := f j (l.trans a.le) b
  have z := (le_abs_self _).trans u
  unfold Anchored at v
  linarith only [v,z,(increasing x).monotone (m l)]

theorem free_iff (h : 0 ≤ H) (m : StrictMono g) :
    Clean (Free x g H) s n ↔ ∃ C, ∀ j, s ≤ j → j < n → Fits x (g j) H C := by
  constructor
  · intro f
    have w : ∃ C, ∀ i ∈ (Ico s n).image g, Fits x i H C := by
      apply (fit_set_iff h).mpr
      intro i a j b l
      obtain ⟨u,p,rfl⟩ := mem_image.mp a
      obtain ⟨v,q,rfl⟩ := mem_image.mp b
      rw [increment _ l]
      rcases (m.le_iff_le.mp l).eq_or_lt with e|e
      · subst v
        rw [sub_self]
        exact mul_nonneg h (add_nonneg (weight_pos _ _).le (weight_pos _ _).le)
      exact le_of_not_gt (f u v (mem_Ico.mp p).1 e (mem_Ico.mp q).2)
    obtain ⟨c,w⟩ := w
    exact ⟨c,fun j a b => w _ (mem_image_of_mem _ (mem_Ico.mpr ⟨a,b⟩))⟩
  rintro ⟨c,w⟩ i j l a b v
  exact v.not_ge ((w i l (a.trans b)).bound (w j (l.trans a.le) b))

end
end ConjectureLab.Collatz.Quarter
