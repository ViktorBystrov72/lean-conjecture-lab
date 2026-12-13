module

public import ConjectureLab.Pack18.Checkpoint
import Mathlib.Tactic.Linarith

/-!
# Certified enclosures at the end of propagation

Consecutive angle cells can share a single rectangle. Each surviving cell is
checked at every homogeneous vertex. Empty cells need no witness.
-/
@[expose] public section
namespace ConjectureLab.Pack18.Clip

structure Rect where
  x : Nat
  X : Nat
  y : Nat
  Y : Nat

structure Slab where
  lo : Nat
  hi : Nat
  rect : Rect

def Rect.accept (b : Rect) (v : Vertex) : Bool :=
  b.x*v.d ≤ v.a && v.a ≤ b.X*v.d && b.y*v.d ≤ v.b && v.b ≤ b.Y*v.d

def Rect.holds (b : Rect) (p : Pose) :=
  (b.x:ℝ) ≤ Clip.X p ∧ Clip.X p ≤ b.X ∧ (b.y:ℝ) ≤ Clip.Y p ∧ Clip.Y p ≤ b.Y

def Slab.holds (b : Slab) (K : Nat) (p : Pose) :=
  b.lo < b.hi ∧ b.hi ≤ K ∧ p.t ∈ Set.Icc (t K b.lo) (t K b.hi) ∧ b.rect.holds p

def enclosure (K : Nat) : Nat → Row → List Slab → Bool
  | _,[],_ => true
  | i,p::r,[] => p.isEmpty && enclosure K (i+1) r []
  | i,p::r,b::bs =>
    (p.isEmpty || (b.lo ≤ i && i < b.hi && b.hi ≤ K && cycle b.rect.accept p)) &&
      enclosure K (i+1) r (if b.hi ≤ i+1 then bs else b::bs)

variable {b : Rect} {v : Vertex} {p : Pose} {K k i : Nat} {r : Row} {ps : Poly} {bs : List Slab}

theorem Rect.vertex (ok : b.accept v) (h : v.Bounds) :
    (b.x:ℝ) ≤ v.x ∧ v.x ≤ b.X ∧ (b.y:ℝ) ≤ v.y ∧ v.y ≤ b.Y := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at ok
  have pos : 0 < (v.d:ℝ) := by exact_mod_cast h.pos
  simp only [Vertex.x,Vertex.y,le_div_iff₀ pos,div_le_iff₀ pos]
  exact ⟨by exact_mod_cast ok.1.1.1,by exact_mod_cast ok.1.1.2,by exact_mod_cast ok.1.2,
    by exact_mod_cast ok.2⟩

theorem Rect.sound (enc : Enclosed b.accept (Clip.X p) (Clip.Y p)) : b.holds p := by
  obtain ⟨a,ha,oa,ua⟩ := enc (-1) 0
  obtain ⟨b',hb,ob,ub⟩ := enc 1 0
  obtain ⟨c,hc,oc,uc⟩ := enc 0 (-1)
  obtain ⟨d,hd,od,ud⟩ := enc 0 1
  exact ⟨by linarith only [ua,(vertex oa ha).1],by linarith only [ub,(vertex ob hb).2.1],
    by linarith only [uc,(vertex oc hc).2.2.1],by linarith only [ud,(vertex od hd).2.2.2]⟩

theorem enclosure_sound (ok : enclosure K k r bs) (band : InBand K (k+i) p.t)
    (read : r[i]? = some ps) (hp : Bound p ps) : ∃ b ∈ bs, b.holds K p := by
  induction r generalizing k i bs with
  | nil => simp at read
  | cons a r ih =>
    cases bs with
    | nil =>
      rw [enclosure,Bool.and_eq_true] at ok
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at read
        exact False.elim (hp.1 (read ▸ List.isEmpty_iff.mp ok.1))
      | succ i =>
        rw [show k+i.succ=k+1+i by omega] at band
        exact ih ok.2 band read
    | cons b bs =>
      rw [enclosure,Bool.and_eq_true] at ok
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at read
        subst a
        rcases Bool.or_eq_true_iff.mp ok.1 with z|test
        · exact False.elim (hp.1 (List.isEmpty_iff.mp z))
        simp only [Bool.and_eq_true,decide_eq_true_eq] at test
        obtain ⟨⟨⟨lo,hi⟩,up⟩,cycleOK⟩ := test
        have pos := Nat.zero_lt_of_lt band.1
        refine ⟨b,List.mem_cons_self,lo.trans_lt hi,up,⟨?_,?_⟩,
          Rect.sound (cycle_sound cycleOK hp.2)⟩
        · exact (tle pos lo).trans band.2.1
        · exact band.2.2.trans (tle pos hi)
      | succ i =>
        rw [show k+i.succ=k+1+i by omega] at band
        obtain ⟨u,hu,good⟩ := ih ok.2 band read
        refine ⟨u,?_,good⟩
        split at hu
        · exact List.mem_cons_of_mem _ hu
        · exact hu

structure Enveloped (s : Input) (K : Nat) (m : Mark) (bs : List Slab) : Prop where
  used : s.used m
  holds : ∀ L a, Instance s L a → ∃ b ∈ bs, b.holds K (a m)

theorem enclose (s : Input) (K : Nat) (m : Mark) (r : Row) (cert : Certified s K m r)
    (bs : List Slab) (ok : enclosure K 0 r bs) : Enveloped s K m bs := by
  refine ⟨cert.used,?_⟩
  intro L a h
  obtain ⟨i,p,band,read,hp⟩ := cert.holds L a h
  exact enclosure_sound ok (by simpa using band) read hp

end ConjectureLab.Pack18.Clip
