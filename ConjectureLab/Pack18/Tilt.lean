module

public import ConjectureLab.Pack18.MapPatch
public import ConjectureLab.Pack18.Faces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Signed transverse tests on the two possible forward faces -/
@[expose] public section
namespace ConjectureLab.Pack18.Guard
open Bridge ConjectureLab.PackingEndpoint

def highTilt (t s z : I) :=
  t.nonneg && s.nonneg &&
  (t.le s || (t.right.minus s.left).le ((I.half.plus z).times (I.one.plus (t.right.times s.left))))

def tilt (t s z : I) := highTilt t s z && highTilt s t z.neg

theorem halfDiff_mono {t s T S : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ S) (a : t ≤ T) (b : S ≤ s) :
    halfDiff t s ≤ halfDiff T S := by
  have ht' := ht.trans a
  have hs' := hs.trans b
  have c : 0 < 1+t*s := by positivity
  have d : 0 < 1+T*S := by positivity
  rw [halfDiff,halfDiff,div_le_div_iff₀ c d]
  have u := mul_nonneg (sub_nonneg.mpr a) (show 0 ≤ 1+s*S by positivity)
  have v := mul_nonneg (sub_nonneg.mpr b) (show 0 ≤ 1+t*T by positivity)
  linarith only [u,v]

variable {x y z : ℝ} {a b c : I}

theorem highTilt_sound (t : a.Has x) (s : b.Has y) (g : c.Has z) (ok : highTilt a b c)
    (pos : 0 < halfDiff x y) : halfDiff x y ≤ 1/2+z := by
  simp only [highTilt,Bool.and_eq_true,Bool.or_eq_true] at ok
  obtain ⟨⟨t0,s0⟩,ok⟩ := ok
  have hx := t.nonneg t0
  have hy := s.nonneg s0
  rcases ok with e|e
  · have contra : halfDiff x y ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (t.le s e)) (by positivity)
    exact False.elim (pos.not_ge contra)
  obtain ⟨_,T,_,ht,_,up⟩ := t.ends
  obtain ⟨S,_,hs,_,lo,_⟩ := s.ends
  have tt := hx.trans up
  have ss := hs.nonneg s0
  apply (halfDiff_mono hx ss up lo).trans
  exact (div_le_iff₀ (by positivity : 0 < 1+T*S)).mpr
    ((ht.minus hs).le ((I.has_half.plus g).times (I.has_one.plus (ht.times hs))) e)

theorem tilt_sound (t : a.Has x) (s : b.Has y) (g : c.Has z) (ok : tilt a b c) :
    Tilt (halfDiff x y) z := by
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨highTilt_sound t s g u,?_⟩
  have rev : -halfDiff x y = halfDiff y x := by
    rw [halfDiff,halfDiff,← neg_div,neg_sub,mul_comm x y]
  intro neg
  have pos := neg_pos.mpr neg
  rw [rev] at pos ⊢
  exact highTilt_sound s t g.neg v pos

def front (u d : V) :=
  let normal := u.scalar d
  I.half.le normal || (I.half.neg.lt normal && (u.perp.scalar d).absolute.lt I.half)

def forward (u d : V) :=
  (u.perp.scalar d).absolute.lt I.one && I.one.neg.lt (u.scalar d)

theorem front_sound {u d : V} {w v : Point} (hw : u.Has w) (hv : d.Has v) (ok : front u d) :
    Front w v := by
  simp only [front,Bool.or_eq_true,Bool.and_eq_true] at ok
  exact ok.imp (I.has_half.le (hw.scalar hv)) fun h =>
    ⟨I.has_half.neg.lt (hw.scalar hv) h.1,(hw.perp.scalar hv).absolute.lt I.has_half h.2⟩

theorem forward_sound {u d : V} {w v : Point} (hw : u.Has w) (hv : d.Has v) (ok : forward u d) :
    Forward w v := by
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨(hw.perp.scalar hv).absolute.lt I.has_one u,I.has_one.neg.lt (hw.scalar hv) v⟩

end ConjectureLab.Pack18.Guard
