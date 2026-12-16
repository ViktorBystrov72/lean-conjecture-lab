import RemoteBoxGrid
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Brunn–Minkowski for nonempty compact subsets of three-space

Cut the first grid between its children. Cut the other in the
same proportion of volume, then add the two inequalities on
separated sides. Pass from grids to compact sets by outer regularity.
-/

namespace OrourkeSofa.Remote.Brunn

open Set MeasureTheory Metric BoxSum BoxGrid Modulus
open scoped Pointwise
noncomputable section

variable {A B C U T : Set P} {m n k : ℕ} {i : Fin 3} {s t : ℝ}

theorem enlarge (a : A ⊆ U) (b : B ⊆ T) : A+B ⊆ U+T := by
  intro x hx
  obtain ⟨u,l,v,r,e⟩ := Set.mem_add.mp hx
  exact Set.mem_add.mpr ⟨u,a l,v,b r,e⟩

theorem separated (a : IsCompact A) (b : IsCompact B) (c : IsCompact C)
    (h : A ⊆ BoxCut.low i s) (l : B ⊆ BoxCut.high i s) (t : ℝ) :
    vol (A+(C ∩ BoxCut.low i t)) + vol (B+(C ∩ BoxCut.high i t)) ≤ vol ((A ∪ B)+C) := by
  have u : A+(C ∩ BoxCut.low i t) ⊆ BoxCut.low i (s+t) := by
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Set.mem_add.mp hx
    exact add_le_add (show y i ≤ s from h hy) (show z i ≤ t from hz.2)
  have v : B+(C ∩ BoxCut.high i t) ⊆ BoxCut.high i (s+t) := by
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Set.mem_add.mp hx
    exact add_le_add (show s ≤ y i from l hy) (show t ≤ z i from hz.2)
  rw [← BoxCut.add (sum_compact a (c.inter_right (BoxCut.closed_low i t)))
    (sum_compact b (c.inter_right (BoxCut.closed_high i t))) u v]
  exact Grow.mono (union_subset (enlarge subset_union_left inter_subset_left)
    (enlarge subset_union_right inter_subset_left)) (sum_compact (a.union b) c)

def proved (d : ℕ) := ∀ {m n : ℕ} {A B : Set P}, m+n < d →
    Grid m A → Grid n B → 0 < vol A → 0 < vol B → gain (vol A) (vol B) ≤ vol (A+B)

theorem combine (a : Grid m A) (b : Grid n B) (c : Grid k C)
    (h : A ⊆ BoxCut.low i s) (l : B ⊆ BoxCut.high i s)
    (ab : 0 < vol (A ∪ B)) (vc : 0 < vol C) (ih : proved (m+n+k)) :
    gain (vol (A ∪ B)) (vol C) ≤ vol ((A ∪ B)+C) := by
  have am := positive a
  have bn := positive b
  have u := compact a
  have v := compact b
  have w := compact c
  have e := BoxCut.add u v h l
  rcases (nonneg A).eq_or_lt with z|va
  · have f : vol (A ∪ B) = vol B := by linarith
    rw [f] at ab ⊢
    exact (ih (by omega : n+k < m+n+k) b c ab vc).trans (Grow.mono
      (enlarge subset_union_right (Subset.refl C)) (sum_compact (u.union v) w))
  rcases (nonneg B).eq_or_lt with z|vb
  · have f : vol (A ∪ B) = vol A := by linarith
    rw [f] at ab ⊢
    exact (ih (by omega : m+k < m+n+k) a c ab vc).trans (Grow.mono
      (enlarge subset_union_left (Subset.refl C)) (sum_compact (u.union v) w))
  let r := vol A / vol (A ∪ B)
  have rp : 0 < r := div_pos va ab
  have rq : 0 < 1-r := sub_pos.mpr ((div_lt_one ab).mpr (by linarith))
  have x : r * vol (A ∪ B) = vol A := div_mul_cancel₀ _ ab.ne'
  have y : (1-r)*vol (A ∪ B) = vol B := by linarith
  obtain ⟨t,j,g⟩ := BoxCut.divide w i (mul_pos rp vc).le (by nlinarith)
  rw [show vol C-r*vol C = (1-r)*vol C by ring] at g
  obtain ⟨c₁,c₂⟩ := clip c i t
  have left := ih (by omega : m+k < m+n+k) a c₁ va (j.symm ▸ mul_pos rp vc)
  have right := ih (by omega : n+k < m+n+k) b c₂ vb (g.symm ▸ mul_pos rq vc)
  have i₁ := homogeneous rp.le ab.le vc.le
  have i₂ := homogeneous rq.le ab.le vc.le
  rw [x,← j] at i₁
  rw [y,← g] at i₂
  rw [i₁] at left
  rw [i₂] at right
  exact le_trans (by linarith only [left,right]) (separated u v w h l t)

theorem present (a : 0 < vol A) : A.Nonempty := by
  by_contra e
  simp [Set.not_nonempty_iff_eq_empty.mp e,vol] at a

theorem grids (a : Grid m A) (b : Grid n B) (ha : 0 < vol A) (hb : 0 < vol B) :
    gain (vol A) (vol B) ≤ vol (A+B) := by
  generalize e : m+n = d
  induction d using Nat.strong_induction_on generalizing m n A B with
  | ind d ih =>
    have u : proved d := by
      intro m n A B h a b va vb
      exact ih _ h a b va vb rfl
    cases a with
    | empty => simp [vol] at ha
    | join i s x y h l =>
      rw [← e] at u
      exact combine x y b h l ha hb u
    | block p q =>
      cases b with
      | empty => simp [vol] at hb
      | join i s x y h l =>
        rw [← e,add_comm 1] at u
        rw [symmetric,add_comm]
        exact combine x y (.block p q) h l hb ha u
      | block l r =>
        exact boxes (nonempty_Icc.mp (present ha)) (nonempty_Icc.mp (present hb))

theorem surrounding (a : IsCompact A) (b : IsCompact B) (h : IsOpen U) (j : A+B ⊆ U) :
    ∃ m n X Y, Grid m X ∧ Grid n Y ∧ A ⊆ X ∧ B ⊆ Y ∧ X+Y ⊆ U := by
  obtain ⟨r,hr,sub⟩ := (sum_compact a b).exists_thickening_subset_open h j
  obtain ⟨m,X,u,e,v⟩ := approximate a (show 0 < r/3 by positivity)
  obtain ⟨n,Y,w,f,t⟩ := approximate b (show 0 < r/3 by positivity)
  refine ⟨m,n,X,Y,u,w,e,f,fun p hp => sub ?_⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_add.mp hp
  obtain ⟨z,g,q⟩ := v x hx
  obtain ⟨o,l,i⟩ := t y hy
  refine mem_thickening_iff.mpr ⟨z+o,Set.mem_add.mpr ⟨z,g,o,l,rfl⟩,?_⟩
  refine lt_of_le_of_lt ((dist_pi_le_iff (show 0 ≤ 2*r/3 by positivity)).mpr ?_) (by linarith)
  intro j
  simp only [Pi.add_apply,Real.dist_eq,abs_le]
  constructor <;> linarith [(abs_le.mp (q j)).1,(abs_le.mp (q j)).2,
    (abs_le.mp (i j)).1,(abs_le.mp (i j)).2]

theorem solid (a : IsCompact A) (b : IsCompact B) (ha : 0 < vol A) (hb : 0 < vol B) :
    gain (vol A) (vol B) ≤ vol (A+B) := by
  by_contra! bad
  have c := sum_compact a b
  have p := (nonneg _).trans bad.le
  have small : volume (A+B) < ENNReal.ofReal (gain (vol A) (vol B)) := by
    rw [← ENNReal.toReal_lt_toReal c.measure_ne_top ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal p]
    exact bad
  obtain ⟨U,i,f,t⟩ := (A+B).exists_isOpen_lt_of_lt _ small
  obtain ⟨m,n,X,Y,u,v,g,h,j⟩ := surrounding a b f i
  have less := (measure_mono (μ:=volume) j).trans_lt t
  rw [← ENNReal.toReal_lt_toReal (sum_compact (compact u) (compact v)).measure_ne_top
    ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal p] at less
  have x := Grow.mono g (compact u)
  have y := Grow.mono h (compact v)
  apply less.not_ge
  refine le_trans ?_ (grids u v (ha.trans_le x) (hb.trans_le y))
  exact pow_le_pow_left₀ (add_nonneg (pos ha.le) (pos hb.le))
    (add_le_add (mono ha.le x) (mono hb.le y)) _

theorem one (a : IsCompact A) (b : IsCompact B) (h : A.Nonempty) : vol B ≤ vol (A+B) := by
  obtain ⟨x,hx⟩ := h
  rw [← recenter_vol B (-x)]
  apply Grow.mono _ (sum_compact a b)
  rintro _ ⟨y,hy,rfl⟩
  exact Set.mem_add.mpr ⟨x,hx,y,hy,by abel⟩

theorem inequality (a : IsCompact A) (b : IsCompact B) (ha : A.Nonempty) (hb : B.Nonempty) :
    root (vol A) + root (vol B) ≤ root (vol (A+B)) := by
  refine compare (add_nonneg (pos (nonneg _)) (pos (nonneg _))) ?_
  rw [cube (nonneg _)]
  rcases (nonneg A).eq_or_lt with z|u
  · rw [← z,show root 0 = 0 by simp [root],zero_add,cube (nonneg _)]
    exact one a b ha
  rcases (nonneg B).eq_or_lt with z|v
  · rw [← z,show root 0 = 0 by simp [root],add_zero,cube (nonneg _),add_comm A B]
    exact one b a hb
  exact solid a b u v

#print axioms enlarge
#print axioms separated
#print axioms combine
#print axioms present
#print axioms grids
#print axioms surrounding
#print axioms solid
#print axioms one
#print axioms inequality

end
end OrourkeSofa.Remote.Brunn
