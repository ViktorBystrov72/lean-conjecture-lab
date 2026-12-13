module

public import ConjectureLab.Pack18.FaceCheck
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Convexity of the chord-strip condition in each argument

When the initial endpoint moves, the determinant can also be evaluated
using the final endpoint. This avoids treating two occurrences of the
initial endpoint as independent coordinates.
-/
@[expose] public section
namespace ConjectureLab.Pack18.Guard
open Bridge ConjectureLab.PackingEndpoint

noncomputable def mix (a b : ℝ) (P Q : Point) : Point :=
  (a*P.1+b*Q.1,a*P.2+b*Q.2)

def ConvexTest (f : Point → Prop) :=
  ∀ {x y : Point} {a b : ℝ}, 0 ≤ a → 0 ≤ b → a+b=1 → f x → f y → f (mix a b x y)

def boxTest (v : V) (f : V → Bool) :=
  f v || (f ⟨v.x.left,v.y.left⟩ && f ⟨v.x.left,v.y.right⟩ &&
    f ⟨v.x.right,v.y.left⟩ && f ⟨v.x.right,v.y.right⟩)

private theorem weights {l h x : ℝ} (lo : l ≤ x) (hi : x ≤ h) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b=1 ∧ a*l+b*h=x := by
  rcases lt_or_eq_of_le (lo.trans hi) with lt|eq
  · have pos := sub_pos.mpr lt
    refine ⟨(h-x)/(h-l),(x-l)/(h-l),div_nonneg (sub_nonneg.mpr hi) pos.le,
      div_nonneg (sub_nonneg.mpr lo) pos.le,?_,?_⟩ <;> field_simp <;> ring
  · exact ⟨1,0,zero_le_one,le_refl _,by ring,by linarith⟩

theorem boxTest_sound {f : Point → Prop} {g : V → Bool} {b : V} {z : Point}
    (conv : ConvexTest f) (ver : ∀ (v : V) (p : Point), v.Has p → g v → f p)
    (box : b.Has z) (ok : boxTest b g) : f z := by
  simp only [boxTest,Bool.or_eq_true,Bool.and_eq_true] at ok
  rcases ok with easy | ⟨⟨⟨a,c⟩,d⟩,e⟩
  · exact ver _ _ box easy
  obtain ⟨x,X,xl,xh,lo,hi⟩ := box.1.ends
  obtain ⟨y,Y,yl,yh,left,right⟩ := box.2.ends
  obtain ⟨i,j,u,v,w,r⟩ := weights lo hi
  obtain ⟨k,m,s,t,o,q⟩ := weights left right
  have p := conv s t o (ver _ (x,y) ⟨xl,yl⟩ a) (ver _ (x,Y) ⟨xl,yh⟩ c)
  have p' := conv s t o (ver _ (X,y) ⟨xh,yl⟩ d) (ver _ (X,Y) ⟨xh,yh⟩ e)
  have h := conv u v w p p'
  rw [show mix i j (mix k m (x,y) (x,Y)) (mix k m (X,y) (X,Y)) = z by
    apply Prod.ext
    · dsimp only [mix]
      rw [← add_mul,← add_mul,o,one_mul,one_mul,r]
    · dsimp only [mix]
      rw [q,← add_mul,w,one_mul]] at h
  exact h

def Clear (u D T : Point) := |dot (quarter u) D| + 2*|det D T| < dot u D
def Strip (u Z P Q : Point) := Clear u (Q-P) (P-Z)

variable {u v P Q D X Y Z T : Point} {a b : ℝ}

theorem abs_mix (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : ℝ) :
    |a*x+b*y| ≤ a*|x| + b*|y| := by
  simpa only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using abs_add_le (a*x) (b*y)

theorem positive_mix {x y X Y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 1 ≤ a+b)
    (l : x < X) (r : y < Y) : a*x+b*y < a*X+b*Y := by
  rcases lt_or_eq_of_le ha with pa|z
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left l pa) (mul_le_mul_of_nonneg_left r.le hb)
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left l.le ha)
      (mul_lt_mul_of_pos_left r (by linarith only [z,h]))

theorem Clear.mix_direction (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 1 ≤ a+b)
    (l : Clear u D T) (r : Clear v D T) : Clear (mix a b u v) D T := by
  have e : dot (mix a b u v) D = a*dot u D+b*dot v D := by simp only [mix,dot]; ring
  have g : dot (quarter (mix a b u v)) D =
      a*dot (quarter u) D+b*dot (quarter v) D := by simp only [mix,dot,quarter]; ring
  unfold Clear at *
  rw [e,g]
  have gain := mul_le_mul_of_nonneg_right h (abs_nonneg (det D T))
  linarith only [gain,abs_mix ha hb (dot (quarter u) D) (dot (quarter v) D),
    positive_mix ha hb h l r]

theorem Clear.mix_delta (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b=1)
    (l : Clear u X T) (r : Clear u Y T) : Clear u (mix a b X Y) T := by
  have e (w : Vec) : dot w (mix a b X Y) = a*dot w X+b*dot w Y := by simp only [mix,dot]; ring
  have g : det (mix a b X Y) T = a*det X T + b*det Y T := by simp only [mix,det]; ring
  unfold Clear at *
  rw [e,e,g]
  linarith only [abs_mix ha hb (dot (quarter u) X) (dot (quarter u) Y),
    abs_mix ha hb (det X T) (det Y T),positive_mix ha hb h.ge l r]

theorem strip_final (u Z P : Point) : ConvexTest (Strip u Z P) := by
  intro x y a b ha hb h l r
  unfold Strip
  rw [show mix a b x y-P = mix a b (x-P) (y-P) by
    apply Prod.ext <;> simp only [mix,Prod.fst_sub,Prod.snd_sub]
    · linarith only [congrArg (fun c => c*P.1) h]
    · linarith only [congrArg (fun c => c*P.2) h]]
  exact Clear.mix_delta ha hb h l r

theorem strip_reverse (u Z P Q : Point) : Strip u Z P Q ↔ Clear u (Q-P) (Q-Z) := by
  unfold Strip Clear
  rw [span_det]

theorem strip_first (u Z Q : Point) : ConvexTest (fun p => Strip u Z p Q) := by
  intro x y a b ha hb h l r
  rw [strip_reverse] at l r ⊢
  rw [show Q-mix a b x y = mix a b (Q-x) (Q-y) by
    apply Prod.ext <;> simp only [mix,Prod.fst_sub,Prod.snd_sub]
    · linarith only [congrArg (fun c => c*Q.1) h]
    · linarith only [congrArg (fun c => c*Q.2) h]]
  exact Clear.mix_delta ha hb h l r

end ConjectureLab.Pack18.Guard
