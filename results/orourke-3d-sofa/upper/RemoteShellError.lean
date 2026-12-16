import RemoteShellMetric

/-!
# Volume error from errors in the material

For saturated bodies in a common box, the volume of the symmetric
difference is at most 216 times the Euclidean Hausdorff error times
the sum of the three different face areas. Both differences use
a single family of strips.
-/

namespace OrourkeSofa.Remote.ShellError

open Set Matrix MeasureTheory ShellMetric Octants RaySum Saturation
noncomputable section

variable {S B C : Set P} {p q k l u : P} {r t : ℝ}

def band (S B : Set P) (r : ℝ) :=
  {p ∈ S | ∃ q ∈ frontier B, sqDist p q ≤ r^2}

theorem error {x : P} (h : sqDist p q ≤ r^2)
    (i : sqDist (p+t • k) x ≤ r^2) (a : 0 < r) (b : 12*r ≤ t) :
    cone k q x := by
  refine ⟨t,by linarith,?_⟩
  have f (j : Fin 3) :
      (x j-(q+t • k) j)^2 ≤ 2*(x j-(p+t • k) j)^2 + 2*(q j-p j)^2 := by
    simp only [Pi.add_apply]
    linarith only [sq_nonneg (x j-(p j+(t • k) j)+(q j-p j))]
  unfold sqDist at *
  linarith only [h,i,f 0,f 1,f 2,mul_nonneg (sub_nonneg.mpr b)
    (show 0 ≤ t+12*r by linarith)]

theorem exposed (s : saturated B) (c : IsCompact B) (b : IsConnected B)
    (h : near S B r) (a : 0 < r) : band S B r ⊆ RaySum.ends (12*r) S := by
  rintro x ⟨i,y,j,d⟩
  obtain ⟨m,w,o⟩ := missing s c b j
  refine ⟨i,m,w,fun t u v => ?_⟩
  obtain ⟨z,hz,l⟩ := h _ v
  exact o _ hz (error d l a u)

theorem tube (s : saturated B) (c : IsCompact B) (b : IsConnected B)
    (e : IsCompact S) (h : near S B r) (a : 0 < r) (w : l ≤ u) (i : S ⊆ Icc l u) :
    vol (band S B r) ≤ 216*r*sides (u-l) := by
  have m := measure_ne_top_of_subset (show RaySum.ends (12*r) S ⊆ S from fun _ j => j.1)
    (show volume S ≠ ⊤ from e.measure_ne_top)
  refine (measureReal_mono (exposed s c b h a) m).trans ?_
  simpa only [← mul_assoc,show (18:ℝ)*12 = 216 by norm_num] using!
    estimate e w i (show 0 ≤ 12*r by positivity)

theorem self (B : Set P) (r : ℝ) : near B B r := by
  intro p hp
  exact ⟨p,hp,by simp [sqDist]; positivity⟩

theorem either (h : near S B r) (g : near C B r) : near (S ∪ C) B r :=
  fun x hx => hx.elim (h x) (g x)

theorem between (s : saturated B) (c : IsCompact B) (b : IsConnected B)
    (d : near C B r) (a : 0 < r) :
    C \ B ⊆ RaySum.ends (12*r) (B ∪ C) := by
  rintro x ⟨h,g⟩
  exact exposed s c b (either (self B r) d) a ⟨Or.inr h,border c.isClosed d h g⟩

theorem bound (s : saturated B) (c : IsCompact B) (b : IsConnected B)
    (y : saturated C) (e : IsCompact C) (f : IsConnected C)
    (d : near C B r) (j : near B C r) (a : 0 < r)
    (w : l ≤ u) (i : B ∪ C ⊆ Icc l u) :
    vol ((C \ B) ∪ (B \ C)) ≤ 216*r*sides (u-l) := by
  have h := between y e f j a
  rw [union_comm C B] at h
  have m := measure_ne_top_of_subset (show RaySum.ends (12*r) (B ∪ C) ⊆ B ∪ C from fun _ t => t.1)
    (show volume (B ∪ C) ≠ ⊤ from (c.union e).measure_ne_top)
  refine (measureReal_mono (union_subset (between s c b d a) h) m).trans ?_
  simpa only [← mul_assoc,show (18:ℝ)*12 = 216 by norm_num] using!
    estimate (c.union e) w i (show 0 ≤ 12*r by positivity)

theorem loss (c : IsCompact B) (e : IsCompact C) :
    vol C - vol B ≤ vol ((C \ B) ∪ (B \ C)) := by
  have g := (c.union e).measure_ne_top (μ := volume)
  have h := measure_ne_top_of_subset (show (C \ B) ∪ (B \ C) ⊆ B ∪ C from
    union_subset (sdiff_subset.trans subset_union_right) (sdiff_subset.trans subset_union_left)) g
  have v : vol (C \ B) ≤ vol ((C \ B) ∪ (B \ C)) := measureReal_mono subset_union_left h
  apply le_trans _ v
  change volume.real C - volume.real B ≤ volume.real (C \ B)
  rw [measureReal_sdiff' c.measurableSet e.measure_ne_top c.measure_ne_top]
  exact sub_le_sub (Grow.mono subset_union_left (e.union c)) le_rfl

theorem volume_error (s : saturated B) (c : IsCompact B) (b : IsConnected B)
    (y : saturated C) (e : IsCompact C) (f : IsConnected C)
    (d : near C B r) (j : near B C r) (a : 0 < r)
    (w : l ≤ u) (i : B ∪ C ⊆ Icc l u) :
    |vol B - vol C| ≤ 216*r*sides (u-l) := by
  have p := bound s c b y e f d j a w i
  have q := loss e c
  rw [union_comm] at q
  exact abs_sub_le_iff.mpr ⟨q.trans p,(loss c e).trans p⟩

#print axioms error
#print axioms exposed
#print axioms tube
#print axioms self
#print axioms either
#print axioms between
#print axioms bound
#print axioms loss
#print axioms volume_error

end
end OrourkeSofa.Remote.ShellError
