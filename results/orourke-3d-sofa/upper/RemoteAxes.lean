import RemoteViewRecovery

/-!
# The six coordinate views suffice for volume

Orthogonality makes at least one coordinate product nonnegative.
This preserves every wall test including the two disjunctions.
-/

namespace OrourkeSofa.Remote.Axes

open Set Matrix FaceDiagonals Views MaxWedge ViewRecovery
noncomputable section

def axis (i : Fin 3) := spike i 1
def axes := FiveLines.signed (range axis)

variable {B C D : Set P} {k p : P}

theorem nonzero : (0:P) ∉ axes := by
  have h : (0:P) ∉ range axis := by
    rintro ⟨i,m⟩
    have w := congrFun m i
    simp [axis,spike] at w
  simpa [axes,FiveLines.signed] using h

theorem cover : weak axes := by
  intro a b _ _ h
  obtain ⟨i,g⟩ : ∃ i, 0 ≤ a i * b i := by
    by_contra! t
    simp only [dotProduct,Fin.sum_univ_three] at h
    linarith [t 0,t 1,t 2]
  have e : axis i ∈ range axis := ⟨i,rfl⟩
  rcases mul_nonneg_iff.mp g with ⟨s,t⟩|⟨s,t⟩
  · exact ⟨axis i,Or.inl e,by simpa [axis,dot] using s,by simpa [axis,dot] using t⟩
  exact ⟨-axis i,Or.inr (by simp),by simpa [axis,dot] using s,by simpa [axis,dot] using t⟩

theorem line (h : k ∈ D) :
    Visibility.hit k (views D B) = Visibility.hit k B := by
  apply Subset.antisymm
  · rintro p ⟨t,i,j⟩
    obtain ⟨u,a,b⟩ := j k h
    exact ⟨t+u,add_nonneg i a,by rwa [add_smul,← add_assoc]⟩
  rintro _ ⟨t,i,j⟩
  exact ⟨t,i,contains D B j⟩

theorem idempotent (D B : Set P) : views D (views D B) = views D B := by
  ext p
  exact forall_congr' fun _ => forall_congr' fun h => by rw [line h]

theorem poses (B : Set P) : PoseClass.same B (views axes B) := equivalent cover B

theorem recover_volume (m : maximal B) (c : IsCompact B) (b : IsConnected B) (x : p ∈ B) :
    vol (connectedComponentIn (views axes (frontier B)) p) = vol B := by
  rw [Views.boundary c nonzero]
  exact exact_volume cover nonzero m c b x

theorem identical_volume (m : maximal B) (c : IsCompact B) (b : IsConnected B)
    (l : maximal C) (f : IsCompact C) (g : IsConnected C)
    (h : views axes B = views axes C) : vol B = vol C := by
  obtain ⟨p,i,j⟩ := common cover nonzero c b h
  rw [← exact_volume cover nonzero m c b i,h]
  exact exact_volume cover nonzero l f g j

theorem recover_body (m : inclusionMaximal B) (c : IsCompact B) (b : IsConnected B)
    (x : p ∈ B) : connectedComponentIn (views axes (frontier B)) p = B := by
  rw [Views.boundary c nonzero]
  exact exact_body cover nonzero m c b x

theorem identical (m : inclusionMaximal B) (c : IsCompact B) (b : IsConnected B)
    (l : inclusionMaximal C) (f : IsCompact C) (g : IsConnected C)
    (h : views axes B = views axes C) : B = C := by
  obtain ⟨p,i,j⟩ := common cover nonzero c b h
  exact (exact_body cover nonzero m c b i).symm.trans
    ((congrArg (fun T => connectedComponentIn T p) h).trans (exact_body cover nonzero l f g j))

#print axioms nonzero
#print axioms cover
#print axioms line
#print axioms idempotent
#print axioms poses
#print axioms recover_volume
#print axioms identical_volume
#print axioms recover_body
#print axioms identical

end
end OrourkeSofa.Remote.Axes
