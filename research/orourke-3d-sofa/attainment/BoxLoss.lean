import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The two separated diagonals in BOX_LOSS.md. These topological lemmas
do not assume a path or a bound on transfers. The measure estimates
and the rational interval cover are separate.
-/

open Set

namespace OrourkeSofa.BoxLoss

variable {X : Type*} [TopologicalSpace X]

/-- On A the sign of r measures which coordinate of the axis is larger. -/
theorem diagonal {S A B : Set X} (conn : IsPreconnected S)
    (ha : IsClosed A) (hb : IsClosed B) (cover : S ⊆ A ∪ B)
    {r : X → ℝ} (hr : Continuous r)
    (mark : ∃ x ∈ S ∩ A, 0 ≤ r x) (other : (S ∩ B).Nonempty)
    (switch : ∀ x ∈ S, x ∈ A → x ∈ B → r x < 0) :
    ∃ x ∈ S ∩ A, r x = 0 := by
  let U := A ∩ {x | 0 ≤ r x}
  let V := B ∪ (A ∩ {x | r x ≤ 0})
  have hu : IsClosed U := ha.inter (isClosed_le continuous_const hr)
  have hv : IsClosed V := hb.union (ha.inter (isClosed_le hr continuous_const))
  have h : S ⊆ U ∪ V := by
    intro x hx
    rcases cover hx with a|b
    · rcases le_total 0 (r x) with hp|hn
      · exact Or.inl ⟨a,hp⟩
      · exact Or.inr (Or.inr ⟨a,hn⟩)
    · exact Or.inr (Or.inl b)
  obtain ⟨x,⟨xs,xa⟩,xp⟩ := mark
  obtain ⟨y,ys,yb⟩ := other
  obtain ⟨z,zs,⟨za,zp⟩,zv⟩ := isPreconnected_closed_iff.mp conn U V hu hv h
    ⟨x,xs,xa,xp⟩ ⟨y,ys,Or.inl yb⟩
  rcases zv with zb|⟨_,zn⟩
  · exact False.elim ((switch z zs za zb).not_ge zp)
  · exact ⟨z,⟨zs,za⟩,le_antisymm zn zp⟩

/-- Sector signs agree within a label and differ across labels. -/
theorem sectors {S A B : Set X} (conn : IsPreconnected S)
    (ha : IsClosed A) (hb : IsClosed B) (cover : S ⊆ A ∪ B)
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (fa : ∀ x ∈ S ∩ A, f x ≠ 0) (gb : ∀ x ∈ S ∩ B, g x ≠ 0)
    (switch : ∀ x ∈ S, x ∈ A → x ∈ B → f x*g x < 0)
    {x y : X} (hx : x ∈ S ∩ A) (hy : y ∈ S ∩ B) :
    f x*g y < 0 := by
  let U := (A ∩ {x | 0 ≤ f x}) ∪ (B ∩ {x | g x ≤ 0})
  let V := (A ∩ {x | f x ≤ 0}) ∪ (B ∩ {x | 0 ≤ g x})
  have hu : IsClosed U := (ha.inter (isClosed_le continuous_const hf)).union
    (hb.inter (isClosed_le hg continuous_const))
  have hv : IsClosed V := (ha.inter (isClosed_le hf continuous_const)).union
    (hb.inter (isClosed_le continuous_const hg))
  have h : S ⊆ U ∪ V := by
    intro z hz
    rcases cover hz with a|b
    · rcases le_total 0 (f z) with hp|hn
      · exact Or.inl (Or.inl ⟨a,hp⟩)
      · exact Or.inr (Or.inl ⟨a,hn⟩)
    · rcases le_total (g z) 0 with hn|hp
      · exact Or.inl (Or.inr ⟨b,hn⟩)
      · exact Or.inr (Or.inr ⟨b,hp⟩)
  have sep : (S ∩ U).Nonempty → (S ∩ V).Nonempty → False := by
    intro u v
    obtain ⟨z,zs,zu,zv⟩ := isPreconnected_closed_iff.mp conn U V hu hv h u v
    rcases zu with ⟨a,p⟩|⟨b,n⟩ <;> rcases zv with ⟨a',n'⟩|⟨b',p'⟩
    · exact fa z ⟨zs,a⟩ (le_antisymm n' p)
    · exact (switch z zs a b').not_ge (mul_nonneg p p')
    · exact (switch z zs a' b).not_ge (mul_nonneg_of_nonpos_of_nonpos n' n)
    · exact gb z ⟨zs,b⟩ (le_antisymm n p')
  rcases (fa x hx).lt_or_gt with n|p <;> rcases (gb y hy).lt_or_gt with n'|p'
  · exact False.elim (sep ⟨y,hy.1,Or.inr ⟨hy.2,n'.le⟩⟩ ⟨x,hx.1,Or.inl ⟨hx.2,n.le⟩⟩)
  · exact mul_neg_of_neg_of_pos n p'
  · exact mul_neg_of_pos_of_neg p n'
  · exact False.elim (sep ⟨x,hx.1,Or.inl ⟨hx.2,p.le⟩⟩ ⟨y,hy.1,Or.inr ⟨hy.2,p'.le⟩⟩)

theorem gate (j a m u k : ℝ) (hk : 0 < k)
    (wide : 2*a < k*(m-u))
    (lo : k*(m-u) ≤ 2*(j+a) ∨ k*(m-u) ≤ 2*a)
    (hi : j ≤ a ∨ 2*(j-a) ≤ k*u) (hu : 0 ≤ u) :
    |j-k*m/4| ≤ a-k*m/4+k*u/2 := by
  rw [abs_le]
  constructor
  · rcases lo with l|l <;> linarith
  · rcases hi with e|e <;> linarith [mul_nonneg hk.le hu]

theorem slab (z p m u : ℝ)
    (left : p*(m-u) ≤ (1/2-z)+p*m/2)
    (right : p*(m-u) ≤ (1/2+z)+p*m/2) :
    |z| ≤ (1-p*m+2*p*u)/2 := by
  rw [abs_le]
  constructor <;> linarith

theorem enlarge (a k l m u : ℝ) (speed : k ≤ l) (cut : 2*u ≤ m) :
    a-l*m/4+l*u/2 ≤ a-k*m/4+k*u/2 := by
  linarith [mul_nonneg (sub_nonneg.mpr speed) (sub_nonneg.mpr cut)]

theorem determinant (c s a b u v : ℝ) (pos : 0 < c)
    (x : c ≤ a) (y : c ≤ b) (cross : u*v ≤ s^2) :
    c^2-s^2 ≤ a*b-u*v := by
  nlinarith [mul_le_mul x y pos.le (pos.le.trans x)]

theorem max_identity (u v : ℝ) :
    2*max |u| |v| = |u+v|+|u-v| := by
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem mean (c s l r z : ℝ) (unit : c^2+s^2=1)
    (norms : l^2+r^2=4) (prod : 2*(c^2-s^2) ≤ l*r)
    (ls : 0 ≤ l) (rs : 0 ≤ r)
    (minavg : z ≥ 0) (squared : 18*z^2=1) :
    c/3 ≤ (l+r)*z/2 := by
  have step : (4*c)^2 ≤ 2*(l+r)^2 := by linarith
  have g : 0 ≤ (l+r)*z := mul_nonneg (add_nonneg ls rs) minavg
  have h : (2*c)^2 ≤ (3*(l+r)*z)^2 := by
    linarith only [step,congrArg (fun t : ℝ => t*(l+r)^2) squared]
  nlinarith

#print axioms diagonal
#print axioms sectors
#print axioms gate
#print axioms slab
#print axioms enlarge
#print axioms determinant
#print axioms max_identity
#print axioms mean

end OrourkeSofa.BoxLoss
