module

public import ConjectureLab.Orourke.RemoteChord
public import ConjectureLab.Orourke.RemoteCritical

/-!
# Squared diameter at most 33 for every passing body

First apply the argument to a chord spanning the entrance support
planes. This bounds the full diameter by sqrt 35. A second application
works for every long chord, because a corner witness has to lie strictly
between its ends in the entrance coordinate.
-/

@[expose] public section

namespace OrourkeSofa.Remote

open Set

noncomputable section

variable {B : Set P} {M : ℝ} {p r : P} {g : Pose}

def diameterSqLE (B : Set P) (d : ℝ) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, sqDist x y ≤ d

lemma span_dist (hn : narrow B) (hp : p ∈ B) (hr : r ∈ B) :
    sqDist p r ≤ (r 0-p 0)^2 + 2 := by
  obtain ⟨hy,hz⟩ := hn r hr p hp
  unfold sqDist
  linarith [sq_coord hy,sq_coord hz]

lemma long_start (hn : narrow B) (hp : p ∈ B) (hr : r ∈ B) (hle : p 0 ≤ r 0)
    (hd : 33 < sqDist p r) : 5 < r 0-p 0 := by
  by_contra! h
  have h₁ : |r 0-p 0| ≤ 5 := by rwa [abs_of_nonneg (sub_nonneg.mpr hle)]
  linarith [span_dist hn hp hr,sq_coord h₁]

lemma large_forward {x y : P} (hd : 33 < sqDist x y) (hz : |y 2-x 2| ≤ 1)
    (hy : |y 1-x 1| ≤ y 0-x 0) : 4 < y 0-x 0 := by
  have h₁ := (abs_nonneg _).trans hy
  by_contra! hx
  have h₂ : |y 0-x 0| ≤ 4 := by rwa [abs_of_nonneg h₁]
  unfold sqDist at hd
  linarith [sq_coord hz, sq_coord (hy.trans hx),sq_coord h₂]

lemma long_event (hc : IsCompact B) (hm : moves M B)
    (hp : p ∈ B) (hr : r ∈ B) (hle : p 0 ≤ r 0) (hd : 33 < sqDist p r) :
    ∃ v ∈ settings M B, narrow B ∧ 5 < r 0 - p 0 ∧
      4 < world v r 0 - world v p 0 ∧
      |world v r 1 - world v p 1| ≤ world v r 0 - world v p 0 ∧
      (world v r 1 - world v p 1 = world v r 0 - world v p 0 ∨
        ∃ b ∈ B, M+1 ≤ world v b 1) := by
  obtain ⟨a,b,ha,hb,hw⟩ := hm
  have h₀ : a ∈ settings M B := by simpa using hw.somePath_mem 0
  have hn := entry_narrow h₀ ha
  have h₁ := long_start hn hp hr hle hd
  have hs : sweepY p r a ≤ forwardX p r a := by
    simp only [sweepY,forwardX,initial_position ha,add_sub_add_right_eq_sub]
    exact (hn r hr p hp).1.trans (by linarith)
  obtain ⟨v,hv,hy,hz,e⟩ := critical hc ⟨p,hp⟩ ha hb hw hs
  have hz' : |world v r 2 - world v p 2| ≤ 1 := by
    rw [abs_le]
    have h₂ := (hv.2 p hp).2.2.2.1
    have h₃ := (hv.2 r hr).2.2.2.1
    constructor <;> linarith [hz p hp,hz r hr]
  have hvd : 33 < sqDist (world v p) (world v r) := by rwa [rigid hv.1]
  have hx := large_forward hvd hz' hy
  refine ⟨v,hv,hn,h₁,hx,hy,?_⟩
  rcases e with e|e
  · left
    have hx₀ : world v p 0 < 0 := by linarith [(hv.2 r hr).1]
    have hlow := (hv.2 p hp).2.2.2.2.1.resolve_left (not_le.mpr hx₀)
    unfold sweepY forwardX at hy e
    rw [← le_antisymm hy e] at hx
    have hp₁ : 0 ≤ world v r 1 - world v p 1 := by
      by_contra! h
      rw [abs_of_neg h] at hx
      linarith [(hv.2 r hr).2.1]
    exact (abs_of_nonneg hp₁).symm.trans (le_antisymm hy e)
  · exact Or.inr e

lemma support_chord (hc : IsCompact B) (hb : IsConnected B) (hM : 6 ≤ M) (hm : moves M B)
    (hp : p ∈ B) (hr : r ∈ B) (hw : brackets B p r) : sqDist p r ≤ 33 := by
  by_contra! hd
  obtain ⟨v,hv,hn,h₁,hx,hy,e⟩ := long_event hc hm hp hr (hw r hr).1 hd
  have hline := world_near hn hp hr hw (by linarith) hv.1
  have hp₀ : world v p 0 < 0 := by linarith [(hv.2 r hr).1]
  rcases e with e|⟨a,ha,hA⟩
  · obtain ⟨b,hb',bx,by'⟩ := corner hb hv hp hr hp₀ (by linarith [(hv.2 p hp).2.1])
    have lim := diagonal_barrier hline e (mem_image_of_mem _ hb') ⟨bx,by'⟩
      (hv.2 p hp).2.1 (hv.2 r hr).1
    exact hx.not_ge lim
  · obtain ⟨b,hb',bx,by'⟩ := corner hb hv hp ha hp₀ (by linarith)
    have hax := (hv.2 a ha).2.2.2.2.1.resolve_right (by linarith)
    have lim := line_barrier hline hy (mem_image_of_mem _ ha) (mem_image_of_mem _ hb')
      ⟨hax,(hv.2 a ha).1⟩ ⟨bx,(hv.2 b hb').1⟩
    linarith

lemma supports (hc : IsCompact B) (he : B.Nonempty) :
    ∃ p ∈ B, ∃ r ∈ B, brackets B p r := by
  obtain ⟨p,hp⟩ := attained_min hc he north 0
  obtain ⟨r,hr⟩ := attained_max hc he north 0
  rw [north_rot] at hp hr
  refine ⟨p,p.property,r,r.property,?_⟩
  intro x hx
  rw [hp,hr]
  simpa only [north_rot] using bounds hc hx north 0

lemma first_diameter (hc : IsCompact B) (hb : IsConnected B) (hM : 6 ≤ M) (hm : moves M B) :
    diameterSqLE B 35 := by
  obtain ⟨p,hp,r,hr,hpr⟩ := supports hc hb.nonempty
  have e := support_chord hc hb hM hm hp hr hpr
  obtain ⟨g,_,hg,_,hw⟩ := hm
  have hn := entry_narrow (show g ∈ settings M B by simpa using hw.somePath_mem 0) hg
  intro x hx y hy
  have h : |y 0-x 0| ≤ r 0-p 0 := by
    obtain ⟨_,_⟩ := hpr x hx
    obtain ⟨_,_⟩ := hpr y hy
    rw [abs_le]
    constructor <;> linarith
  unfold sqDist at e
  linarith [span_dist hn hx hy,sq_coord h,sq_nonneg (r 1-p 1),sq_nonneg (r 2-p 2)]

lemma sqDist_symm (x y : P) : sqDist x y = sqDist y x := by unfold sqDist; ring

lemma horizontal_bound {u v : P} (h : sqDist u v ≤ 35) : v 0-u 0 < 6 := by
  unfold sqDist at h
  nlinarith [sq_nonneg (v 1-u 1),sq_nonneg (v 2-u 2)]

lemma height_bound {u v : P} (h : sqDist u v ≤ 35) : v 1-u 1 < 6 := by
  unfold sqDist at h
  nlinarith [sq_nonneg (v 0-u 0),sq_nonneg (v 2-u 2)]

lemma between_supports {b : P} (hn : narrow B) (hD : diameterSqLE B 35)
    (hp : p ∈ B) (hr : r ∈ B) (hb : b ∈ B) (h₁ : 5 < r 0-p 0)
    (hx : 9 < sqDist b p) (hy : 9 < sqDist r b) : p 0 ≤ b 0 ∧ b 0 ≤ r 0 := by
  constructor
  · by_contra! h
    have h' := horizontal_bound (hD b hb r hr)
    have h'' : |p 0-b 0| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    linarith [sq_coord h'',span_dist hn hb hp]
  · by_contra! h
    have h' := horizontal_bound (hD p hp b hb)
    have h'' : |b 0-r 0| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    linarith [sq_coord h'',span_dist hn hr hb]

lemma all_chords (hc : IsCompact B) (hb : IsConnected B) (hM : 6 ≤ M) (hm : moves M B)
    (hp : p ∈ B) (hr : r ∈ B) (hle : p 0 ≤ r 0) : sqDist p r ≤ 33 := by
  by_contra! hd
  have hD := first_diameter hc hb hM hm
  obtain ⟨v,hv,hn,h₁,hx,_,e⟩ := long_event hc hm hp hr hle hd
  have hp₀ : world v p 0 < 0 := by linarith [(hv.2 r hr).1]
  rcases e with e|⟨a,ha,hA⟩
  · obtain ⟨b,hb',bx,by'⟩ := corner hb hv hp hr hp₀ (by linarith [(hv.2 p hp).2.1])
    have hx' : 9 < sqDist b p := by
      rw [← rigid hv.1 b p,sqDist]
      have hxx : world v p 0 - world v b 0 < -3 := by linarith [(hv.2 r hr).1]
      nlinarith [sq_nonneg (world v p 1-world v b 1),sq_nonneg (world v p 2-world v b 2)]
    have hy' : 9 < sqDist r b := by
      rw [← rigid hv.1 r b,sqDist]
      have hyy : world v b 1 - world v r 1 < -3 := by linarith [(hv.2 p hp).2.1]
      nlinarith [sq_nonneg (world v b 0-world v r 0),sq_nonneg (world v b 2-world v r 2)]
    let S := {x | x ∈ B ∧ p 0 ≤ x 0 ∧ x 0 ≤ r 0}
    have hpb : p ∈ S := ⟨hp,le_rfl,hle⟩
    have hrb : r ∈ S := ⟨hr,hle,le_rfl⟩
    have hbb : b ∈ S := ⟨hb',between_supports hn hD hp hr hb' h₁ hx' hy'⟩
    have hs : narrow S := fun x ix y iy => hn x ix.1 y iy.1
    have hline := world_near hs hpb hrb (fun _ h => h.2) (by linarith) hv.1
    exact hx.not_ge (diagonal_barrier hline e (mem_image_of_mem _ hbb) ⟨bx,by'⟩
      (hv.2 p hp).2.1 (hv.2 r hr).1)
  · have hlow := (hv.2 p hp).2.2.2.2.1.resolve_left (not_le.mpr hp₀)
    have hpa := hD p hp a ha
    rw [← rigid hv.1 p a] at hpa
    linarith [height_bound hpa]

theorem diameter_bound (hc : IsCompact B) (hb : IsConnected B) (hM : 6 ≤ M) (hm : moves M B) :
    diameterSqLE B 33 := by
  intro x hx y hy
  rcases le_total (x 0) (y 0) with e|e
  · exact all_chords hc hb hM hm hx hy e
  · rw [sqDist_symm]
    exact all_chords hc hb hM hm hy hx e

end
end OrourkeSofa.Remote
