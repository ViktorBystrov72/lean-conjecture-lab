import RemoteAnyGrid
import RemoteWallTests
import RemoteSignedCells

/-!
# Exact arithmetic for the finite test at any positive rational gap

Use the existing integer quaternion action and keep the rational gap
as a parameter. All four tests use only differences of site coordinates.
-/

namespace OrourkeSofa.Remote.RationalCells

open Set Matrix Discrete
variable {n : ℕ}

def delta (j : Facet n) (k : Fin 3) (a b : Index n) : ℚ :=
  2*((valueAt j a k : ℚ)-(valueAt j b k : ℚ))/((n:ℚ)*normSq (center j))

def narrow (j : Facet n) (k : Fin 3) (a b : Index n) :=
  delta j k a b ≤ 1+2*(4/(n:ℚ))

instance (j : Facet n) (k : Fin 3) (a b : Index n) : Decidable (narrow j k a b) := by
  unfold narrow
  infer_instance

variable (S : Finset (Index n))

def strip (j : Facet n) (k : Fin 3) := ∀ a b : S, narrow j k a b

def admissible (M : ℚ) (j : Facet n) :=
  (∀ a b : S, delta j 1 a b ≤ M+2+2*(4/(n:ℚ))) ∧
  (∀ a b r : S, narrow j 0 r a ∨ narrow j 1 a b) ∧
  (∀ a b s : S, narrow j 2 b s ∨ narrow j 1 a b) ∧
  (∀ a b r s : S, narrow j 0 r a ∨ narrow j 2 b s ∨ M-2*(4/(n:ℚ)) ≤ delta j 1 b a)

instance (j : Facet n) (k : Fin 3) : Decidable (strip S j k) := by unfold strip; infer_instance
instance (M : ℚ) (j : Facet n) : Decidable (admissible S M j) := by
  unfold admissible
  infer_instance

noncomputable section

def site (j : Facet n) (i : Index n) := matrixOf (facetCenter j) *ᵥ ((2:ℝ) • siteAt i)
def pts (j : Facet n) (i : S) := site j i.val

theorem error_cast (n : ℕ) : ((4/(n:ℚ) : ℚ) : ℝ) = Padded.error n := by
  push_cast
  unfold Padded.error step
  ring

variable (hn : 0 < n)
include hn

theorem delta_cast (j : Facet n) (k : Fin 3) (a b : Index n) :
    (delta j k a b : ℝ) = site j a k-site j b k := by
  have eq := congr_fun (rotation_delta hn j a b) k
  simp only [Pi.sub_apply,realPoint,Pi.smul_apply,smul_eq_mul] at eq
  have pos : 0 < (n : ℝ)*normSq (center j) :=
    mul_pos (by exact_mod_cast hn) (norm_positive hn _)
  have hq := facet_inside hn j (facet_marked j)
  simp only [site,matrix_action hq,rot_smul,Pi.smul_apply,smul_eq_mul,delta]
  push_cast
  rw [eq,div_eq_iff pos.ne']
  ring

theorem narrow_iff (j : Facet n) (k : Fin 3) (a b : Index n) :
    narrow j k a b ↔ site j a k-site j b k ≤ 1+2*Padded.error n := by
  rw [narrow,← Rat.cast_le (K:=ℝ),delta_cast hn]
  simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_one,Rat.cast_ofNat,error_cast]

theorem narrow_strip (j : Facet n) (k : Fin 3) :
    strip S j k ↔ WallTests.strip (pts S j) k (Padded.error n) := by
  simp only [strip,WallTests.strip,pts,narrow_iff hn]

theorem exact_tests (M : ℚ) (j : Facet n) : admissible S M j ↔
    WallTests.tests (pts S j) M (Padded.error n) := by
  have ht (a b : Index n) : delta j 1 a b ≤ M+2+2*(4/(n:ℚ)) ↔
      site j a 1-site j b 1 ≤ (M:ℝ)+2+2*Padded.error n := by
    rw [← Rat.cast_le (K:=ℝ),delta_cast hn]
    simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,error_cast]
  have hg (a b : Index n) : M-2*(4/(n:ℚ)) ≤ delta j 1 a b ↔
      (M:ℝ)-2*Padded.error n ≤ site j a 1-site j b 1 := by
    rw [← Rat.cast_le (K:=ℝ),delta_cast hn]
    simp only [Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,error_cast]
  simp only [admissible,WallTests.tests,pts,narrow_iff hn,ht,hg]

theorem site_test (j : Facet n) (F : P → Prop) :
    AnyGrid.fits (material hn) (orientations hn) (S : Set (Index n)) j F ↔
    WallTests.places (pts S j) F := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨t,fun i => h i.val i.property⟩
  · rintro ⟨t,h⟩
    exact ⟨t,fun i hi => h ⟨i,hi⟩⟩

theorem room_iff {M : ℚ} (hm : 0 < (M:ℝ)) (j : Facet n) : admissible S M j ↔
    AnyGrid.fits (material hn) (orientations hn) (S : Set (Index n)) j
      (Padded.room M (Padded.error n)) := by
  rw [site_test,WallTests.walls _ hm,exact_tests S hn]

theorem start_iff (j : Facet n) : strip S j 1 ∧ strip S j 2 ↔
    AnyGrid.fits (material hn) (orientations hn) (S : Set (Index n)) j
      (Padded.start (Padded.error n)) := by
  rw [site_test,WallTests.entry,narrow_strip S hn,narrow_strip S hn]

theorem end_iff (M : ℚ) (j : Facet n) : strip S j 0 ∧ strip S j 1 ↔
    AnyGrid.fits (material hn) (orientations hn) (S : Set (Index n)) j
      (Padded.finish M (Padded.error n)) := by
  rw [site_test,WallTests.exit,narrow_strip S hn,narrow_strip S hn]

#print axioms error_cast
#print axioms delta_cast
#print axioms narrow_iff
#print axioms narrow_strip
#print axioms exact_tests
#print axioms site_test
#print axioms room_iff
#print axioms start_iff
#print axioms end_iff

end
end OrourkeSofa.Remote.RationalCells
