import RemotePoseSamples

/-!
# The rational predicate on a finite time table

The geometric test needs no comparisons over the reals at a
rational gap. Cleared denominators would give integer comparisons.
-/

namespace OrourkeSofa.Remote.TimedCode

open Set Matrix Schedule TimeMesh PoseSamples Discrete

variable {n R : ℕ}

def spinAt (j : Facet n) (p : Z3) (i : Fin 3) : ℚ :=
  (action (center j) p i:ℚ)/normSq (center j)

def part (z : Code n R) (a : Axis) : ℚ :=
  match a.2 with
  | none => offset z.2 a.1
  | some k => spinAt z.1 (Pi.single k 1) a.1

def oddSite (u : Index n) : Z3 := fun k => 2*((u k).val:ℤ)+1

def atSite (z : Code n R) (u : Index n) (i : Fin 3) : ℚ :=
  spinAt z.1 (oddSite u) i / n + offset z.2 i

abbrev Point := Fin 3 → ℚ
def entry (e : ℚ) (p : Point) :=
  p 0 ≤ e ∧ p 0 ≤ 1+e ∧ -e ≤ p 1 ∧ p 1 ≤ 1+e ∧ -e ≤ p 2 ∧ p 2 ≤ 1+e

def exit (M e : ℚ) (p : Point) :=
  -e ≤ p 0 ∧ p 0 ≤ 1+e ∧ M+1-e ≤ p 1 ∧ p 1 ≤ M+2+e ∧ -e ≤ p 2

def room (M e : ℚ) (p : Point) :=
  p 0 ≤ 1+e ∧ -e ≤ p 1 ∧ p 1 ≤ M+2+e ∧ -e ≤ p 2 ∧
  (-e ≤ p 0 ∨ p 1 ≤ 1+e) ∧ (M+1-e ≤ p 1 ∨ p 2 ≤ 1+e)

variable (M : ℚ) (D : ℕ → ℕ) (S : Finset (Index n)) (A : Tick n → Code n R)

def walls := (∀ i : S, entry (5/(n:ℚ)) (atSite (A 0) i.val)) ∧
  (∀ i : S, exit M (5/(n:ℚ)) (atSite (A (Fin.last n)) i.val)) ∧
  ∀ a, ∀ i : S, room M (5/(n:ℚ)) (atSite (A a) i.val)

def speed := ∀ (j : Fin n) (a b : Tick n) (i : Axis),
  |part (A a) i-part (A b) i| ≤ (D j.val:ℚ)*|(a.val:ℚ)/n-(b.val:ℚ)/n|+
    1/((j.val:ℚ)+1)+4/(n:ℚ)

def valid := Discrete.connected S ∧ walls M S A ∧ speed D A

instance : Decidable (walls M S A) := by unfold walls entry exit room; infer_instance
instance : Decidable (speed D A) := by unfold speed; infer_instance
instance : Decidable (valid M D S A) := by unfold valid; infer_instance

def rows (M : ℚ) (R : ℕ) (D : ℕ → ℕ) (n : ℕ) :=
  Finset.univ.filter (fun S : Finset (Index n) => ∃ A : Tick n → Code n R, valid M D S A)

def size (S : Finset (Index n)) : ℚ := 8*((S.card:ℚ)/(n:ℚ)^3)

def passes (M v : ℚ) (R : ℕ) (D : ℕ → ℕ) (n : ℕ) :=
  ∃ S ∈ rows M R D n, v ≤ size S

instance (v : ℚ) : Decidable (passes M v R D n) := by unfold passes; infer_instance

noncomputable section

theorem size_eq : (size S : ℝ) = count S := by
  unfold size count
  push_cast
  rfl

variable (hn : 0 < n)
include hn

theorem spin_eq (j : Facet n) (p : Z3) (i : Fin 3) :
    (spinAt j p i:ℝ) = (matrixOf (facetCenter j) *ᵥ realPoint p) i := by
  have eq : matrixOf (realQuat (center j)) = matrixOf (facetCenter j) := by
    rw [center_cast hn,matrix_scale (m_pos hn).ne']
  rw [← eq,matrixOf,smul_mulVec,← cast_action,← cast_norm,Pi.smul_apply,smul_eq_mul]
  unfold spinAt realPoint
  push_cast
  rw [div_eq_inv_mul]

theorem part_eq (z : Code n R) (a : Axis) : (part z a:ℝ) = coord (position z) a := by
  rcases a with ⟨i,_|k⟩
  · rfl
  · have e : realPoint (Pi.single k 1) = Pi.single k 1 := by
      funext l
      simp [realPoint,Pi.single_apply]
    change (spinAt _ _ _:ℝ) = matrixOf (facetCenter z.1) i k
    rw [spin_eq hn,e,mulVec_single_one,col_apply]

theorem site_eq (z : Code n R) (u : Index n) (i : Fin 3) :
    (atSite z u i : ℝ) = place (position z) u i := by
  have pos : (n:ℝ) ≠ 0 := by positivity
  have e : realPoint (oddSite u) = (n:ℝ) • ((2:ℝ) • siteAt u) := by
    funext k
    simp [realPoint,oddSite,siteAt,middle]
    field_simp
  rw [atSite,Rat.cast_add,Rat.cast_div,Rat.cast_natCast,spin_eq hn,e,
    mulVec_smul,Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ pos]
  rfl

theorem speed_iff : speed D A ↔ pace hn D (motion A) := by
  have eq (j : Fin n) (a b : Tick n) (i : Axis) :
      |part (A a) i-part (A b) i| ≤ (D j.val:ℚ)*|(a.val:ℚ)/n-(b.val:ℚ)/n|+
        1/((j.val:ℚ)+1)+4/(n:ℚ) ↔
      |coord (motion A a) i-coord (motion A b) i| ≤
        test D j.val (node hn a) (node hn b) 0+4*step n := by
    rw [← Rat.cast_le (K:=ℝ)]
    have t : dist (node hn a) (node hn b) = |(a.val:ℝ)/n-(b.val:ℝ)/n| :=
      Real.dist_eq _ _
    push_cast
    simp only [part_eq hn,test,t,add_zero,motion,step,Nat.cast_add,Nat.cast_one,
      div_eq_mul_inv,one_mul]
  simp only [speed,pace,eq]

theorem walls_iff : walls M S A ↔ sites M (5*step n) S (motion A) := by
  have h (a : Tick n) (i : S) (k : Fin 3) :
      (atSite (A a) i.val k : ℝ) = place (motion A a) i.val k := site_eq hn _ _ _
  have e : ((5/(n:ℚ):ℚ):ℝ) = 5*step n := by unfold step; push_cast; ring
  simp only [walls,entry,exit,room,sites,Snapshot.entry,Padded.start,Padded.finish,Padded.room,
    ← Rat.cast_le (K:=ℝ),Rat.cast_add,Rat.cast_sub,Rat.cast_neg,Rat.cast_one,Rat.cast_ofNat,e,h]

theorem rows_iff : S ∈ rows M R D n ↔
    ∃ A : Tick n → Code n R, Discrete.connected S ∧ pace hn D (motion A) ∧
      sites M (5*step n) S (motion A) := by
  unfold rows
  constructor
  · intro h
    obtain ⟨A,c,w,p⟩ := (Finset.mem_filter.mp h).2
    exact ⟨A,c,(speed_iff D A hn).mp p,(walls_iff M S A hn).mp w⟩
  · rintro ⟨A,c,p,w⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,A,c,(walls_iff M S A hn).mpr w,
      (speed_iff D A hn).mpr p⟩

#print axioms size_eq
#print axioms spin_eq
#print axioms part_eq
#print axioms site_eq
#print axioms speed_iff
#print axioms walls_iff
#print axioms rows_iff

end
end OrourkeSofa.Remote.TimedCode
