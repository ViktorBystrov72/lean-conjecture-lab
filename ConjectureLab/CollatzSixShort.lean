module

public import ConjectureLab.CollatzSixNeighbours

/-!
# A complete test for meetings at dates up to four

At date two all six labels differ. At date three the only duplicate
is the aligned pair four and five modulo eight. The remaining short
cases meet at date four.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Six

open Partners Delays

variable {x t y z i k r : ℕ}

/-- All pairs are tested, even those farther apart than two. -/
def Separate (x t : ℕ) : Prop :=
  ∀ y z, x ≤ y → y < z → z ≤ x+5 → ¬ Meet t y z

/-- A meeting above two with the shortest date of *any* joint label
collision in the six positions. -/
def Earliest (x t : ℕ) : Prop :=
  (∃ y z, Pair x y z ∧ Joined t y z) ∧ ∀ i < t, Separate x i

theorem Separate.before (h : Separate x t) (l : i ≤ t) : Separate x i :=
  fun y z a b c => Coalescence.earlier (h y z a b c) l

private def Test (x t : ℕ) : Prop :=
  ∀ a b : Fin 6, a < b →
    orbit shortcut t (x+a.val) ≠ orbit shortcut t (x+b.val) ∨
    oddSteps t (x+a.val) ≠ oddSteps t (x+b.val)

private instance instTest (x t : ℕ) : Decidable (Test x t) := by
  unfold Test
  infer_instance

private theorem lift_test (e : x=2^t*k+r) (h : Test r t) : Separate x t := by
  rintro y z a b c ⟨u,v⟩
  let m : Fin 6 := ⟨y-x,by omega⟩
  let n : Fin 6 := ⟨z-x,by omega⟩
  have h₁ : y=2^t*k+(r+m.val) := by unfold m; dsimp; omega
  have h₂ : z=2^t*k+(r+n.val) := by unfold n; dsimp; omega
  rw [h₁,h₂,oddSteps_affine,oddSteps_affine] at v
  rw [h₁,h₂,orbit_shortcut_affine,orbit_shortcut_affine,v] at u
  exact (h m n (by change y-x < z-x; omega)).elim
    (fun f => f (Nat.add_left_cancel u)) (fun f => f v)

theorem separate_two (x : ℕ) : Separate x 2 := by
  have f : ∀ u : Fin 4, Test u.val 2 := by decide +kernel
  exact lift_test (by omega : x=2^2*(x/4)+x%4) (f ⟨x%4,by omega⟩)

theorem separate_three (e : 5 ≤ x%8) : Separate x 3 := by
  have f : ∀ u : Fin 8, 5 ≤ u.val → Test u.val 3 := by decide +kernel
  exact lift_test (by omega : x=2^3*(x/8)+x%8) (f ⟨x%8,by omega⟩ e)

theorem early_three (p : 8 ≤ x) (e : x%8 ≤ 4) : Earliest x 3 := by
  exact ⟨⟨_,_,by unfold Pair; omega,aligned_four (by omega : 1 ≤ x/8)⟩,
    fun _ hi => (separate_two _).before (by omega)⟩

private theorem left_four (e : k%4=2) (p : 4 ≤ k) : Joined 4 (4*k) (4*k+2) := by
  have a := (half (show 4*k=2*(2*k) by omega)).join (half (show 2*k=2*k by rfl))
  have b := (half (show 4*k+2=2*(2*k+1) by omega)).join
    (rise (by omega) (show 3*(2*k+1)+1=2*(3*k+2) by omega))
  let u := k/2
  have g : k=2*u := by unfold u; omega
  have f : u%2=1 := by omega
  have s := (a.join (half g)).join (rise f (show 3*u+1=2*((3*u+1)/2) by omega))
  have w := (b.join (half (show 3*k+2=2*(3*u+1) by omega))).join
    (half (show 3*u+1=2*((3*u+1)/2) by omega))
  exact Joined.of_paths s w rfl (by omega)

theorem early_four (p : 8 ≤ x) (e : 6 ≤ x%8 ∨ x%16=5) : Earliest x 4 := by
  refine ⟨?_,fun _ hi => (separate_three (by omega : 5 ≤ x%8)).before (by omega)⟩
  rcases e with f|f
  · let k := (x+3)/4
    have l : 4 ≤ k ∧ k%2=0 ∧ x ≤ 4*k ∧ 4*k ≤ x+2 := by unfold k; omega
    rcases aligned l.1 l.2.1 with m|m
    · exact ⟨_,_,by unfold Pair; omega,m⟩
    exact ⟨_,_,by unfold Pair; omega,m⟩
  let k := (x+3)/4
  have l : 4 ≤ k ∧ k%4=2 ∧ 4*k=x+3 := by unfold k; omega
  exact ⟨_,_,by unfold Pair; omega,left_four l.2.1 l.1⟩

end ConjectureLab.Collatz.Six
