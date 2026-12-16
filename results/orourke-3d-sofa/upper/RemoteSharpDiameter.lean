import RemoteRailTravel
import RemoteMarkVolume

/-!
# Maximum diameter at prescribed clearance

A single body works at every sufficiently large gap. The diameter
is still sharp if the volume is prescribed in a nontrivial interval.
-/

namespace OrourkeSofa.Remote.SharpDiameter

open Matrix Set RailFrame RailBody Limit Distant Clearance Margins
noncomputable section

def exactSquare (B : Set P) (s : ℝ) : Prop :=
  diameterSqLE B s ∧ ∃ p ∈ B, ∃ q ∈ B, sqDist p q = s

variable {B : Set P} {M r s w v : ℝ}

theorem squared (w : ℝ) (p q : P) : sqDist (w • p) (w • q) = w^2*sqDist p q := by
  simp only [sqDist,Pi.smul_apply,smul_eq_mul]
  ring

theorem scales (d : diameterSqLE B s) (w : ℝ) :
    diameterSqLE (copyAt w B) (w^2*s) := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
  rw [squared]
  exact mul_le_mul_of_nonneg_left (d _ hp _ hq) (sq_nonneg _)

theorem scales_exact (d : exactSquare B s) (w : ℝ) :
    exactSquare (copyAt w B) (w^2*s) := by
  obtain ⟨b,p,hp,q,hq,e⟩ := d
  exact ⟨scales b w,_,mem_image_of_mem _ hp,_,mem_image_of_mem _ hq,by rw [squared,e]⟩

theorem bound (hm : 0 < M) (long : D-2 ≤ lengthAt M r) (hr : 0 ≤ r) (hs : r < 1/2)
    (hb : IsConnected B) (pass : passes M r B) :
    diameterSqLE B ((1-2*r)^2*33) := by
  have hw : 0 < 1-2*r := by linarith
  have he : (1-2*r)*lengthAt M r = M+2*r := mul_div_cancel₀ _ hw.ne'
  have p : travels (lengthAt M r) (copyAt (1-2*r)⁻¹ B) :=
    (passage_iff_pos hm hr hw rfl he).mp (by rwa [uncopy hw])
  obtain ⟨a,b⟩ := Compression.room_of_target long le_rfl
  have q := scales (Compression.diameter (copy_connected hb _) a b p) (1-2*r)
  rwa [uncopy hw] at q

theorem base (hv : 0 ≤ v) (hi : v ≤ vol body) :
    ∃ T, IsCompact T ∧ IsConnected T ∧ vol T = v ∧ exactSquare T 33 ∧
      PoseClass.same body T ∧ ∀ L, D-2 ≤ L → travels L T := by
  obtain ⟨T,c,k,p,q,e,f⟩ := MarkVolume.pair properties.1 properties.2 tips.1 tips.2 hv hi
  have g (L : ℝ) (h : D-2 ≤ L) := ClassMax.passage (Compression.room_of_target h le_rfl).1
    f.1 (RailTravel.through h)
  have pass := ClassMax.passage (by norm_num) f.1 RailTravel.six
  exact ⟨T,c,k,e,⟨Compression.diameter k (by norm_num) (by norm_num) pass,
    _,p,_,q,RailBody.length⟩,f,g⟩

theorem attain (hr : 0 ≤ r) (hs : r < 1/2) (hv : 0 ≤ v)
    (hi : v ≤ (1-2*r)^3*(Real.pi/1536)) :
    ∃ T, IsCompact T ∧ IsConnected T ∧ vol T = v ∧ exactSquare T ((1-2*r)^2*33) ∧
      ∀ M, 0 < M → D-2 ≤ lengthAt M r → passes M r T := by
  have hw : 0 < 1-2*r := by linarith
  have g : v/(1-2*r)^3 ≤ vol body :=
    ((div_le_iff₀ (pow_pos hw 3)).mpr (by rw [mul_comm]; exact hi)).trans RailMaterial.volume
  obtain ⟨T,c,k,e,d,_,j⟩ := base (div_nonneg hv (pow_pos hw _).le) g
  refine ⟨_,copy_compact c _,copy_connected k _,?_,scales_exact d (1-2*r),fun M hm h => ?_⟩
  · rw [copy_volume c hw,e,mul_div_cancel₀ _ (pow_pos hw 3).ne']
  · exact insert_margin_pos hm hr hw rfl (mul_div_cancel₀ _ hw.ne') (j (lengthAt M r) h)

theorem relax_bound (hm : D-2 ≤ M) (hb : IsConnected B) (pass : physicalContinuum M B) :
    diameterSqLE B 33 := by
  obtain ⟨a,b⟩ := Compression.room_of_target hm le_rfl
  exact Compression.connected_diameter hb a b pass

theorem decrease (less : s ≤ r) (pass : passes M r B) : passes M s B := by
  have weaken {F : P → Prop} {p : P} (h : safe r F p) : safe s F p := by
    intro x y z a b c d e f
    apply h <;> linarith
  obtain ⟨g,t,a,b,path⟩ := pass
  exact ⟨g,t,fun _ i => weaken (a _ i),fun _ i => weaken (b _ i),
    path.mono (fun _ k => ⟨k.1,fun _ i => weaken (k.2 _ i)⟩)⟩

theorem optimal (hw : 0 < w) (long : D-2 ≤ M) (hb : IsConnected B)
    (d : exactSquare B (w^2*33)) (hr : 0 ≤ r) (p : passes M r B) : r ≤ (1-w)/2 := by
  have m := (Compression.room_of_target long le_rfl).1
  obtain ⟨_,a,i,b,j,e⟩ := d
  have u {q : ℝ} (a₀ : 0 ≤ q) (a₁ : q < 1/2) (a₂ : q ≤ r) : w ≤ 1-2*q := by
    have v := bound m (long.trans (length_increases m a₀ a₁)) a₀ a₁ hb
      (decrease a₂ p) a i b j
    exact le_of_sq_le_sq (by linarith) (by linarith)
  have v := u (q:=0) le_rfl (by norm_num) hr
  rcases lt_or_ge r (1/2) with h|h
  · linarith [u hr h le_rfl]
  · linarith [u (q:=(1-w/2)/2) (by linarith) (by linarith) (by linarith)]

/-- Every diameter wD with 0 < w ≤ 1 has an exact clearance profile
simultaneously over the whole interval of clear lengths. -/
theorem profile (hw : 0 < w) (le : w ≤ 1) (hv : 0 ≤ v) (hi : v ≤ w^3*(Real.pi/1536)) :
    ∃ T, IsCompact T ∧ IsConnected T ∧ vol T = v ∧ exactSquare T (w^2*33) ∧
      ∀ M, D-2 ≤ M → ∀ r, 0 ≤ r → (passes M r T ↔ r ≤ (1-w)/2) := by
  have h : 0 ≤ (1-w)/2 := by linarith
  have l : (1-w)/2 < 1/2 := by linarith
  have eq : 1-2*((1-w)/2) = w := by ring
  obtain ⟨T,a,b,e,d,p⟩ := attain h l hv (by rw [eq]; exact hi)
  rw [eq] at d
  refine ⟨T,a,b,e,d,fun M m r hr => ⟨optimal hw m b d hr,fun v => ?_⟩⟩
  have pos := (Compression.room_of_target m le_rfl).1
  exact decrease v (p M pos (m.trans (length_increases pos h l)))

#print axioms squared
#print axioms scales
#print axioms scales_exact
#print axioms bound
#print axioms base
#print axioms attain
#print axioms relax_bound
#print axioms decrease
#print axioms optimal
#print axioms profile

end
end OrourkeSofa.Remote.SharpDiameter
