module

public import ConjectureLab.Pack18.WallFrame
import Mathlib.Tactic.Linarith

/-! # Rows of occupied tiles in a common coordinate system -/
@[expose] public section
namespace ConjectureLab.Pack18.Guard
open Bridge Wall Wall.Stone

structure Survey (L : ℝ) where
  pose : Mark → Pose
  active : Mark → Prop
  fits : ∀ m, active m → Fits L (pose m)
  apart : ∀ i, active i → ∀ j, active j → i ≠ j →
    Disjoint (pose i).openSquare (pose j).openSquare

structure Cloud where
  key : Mark
  data : List Patch

variable {L : ℝ}

def Seen (t : Survey L) (a : Cloud) := t.active a.key ∧ Among a.data (t.pose a.key)
def Observed (t : Survey L) (a : List Cloud) := ∀ x ∈ a, Seen t x

noncomputable def Survey.project (t : Survey L) (g : List Mirror) : Survey L where
  pose i := projectPose g (t.pose i)
  active := t.active
  fits i hi := projected g (t.fits i hi)
  apart i hi j hj ne := project_apart g (t.fits i hi) (t.fits j hj) (t.apart i hi j hj ne)

def Cloud.project (g : List Mirror) (a : Cloud) : Cloud := ⟨a.key,a.data.map (projectBox g)⟩

variable {t : Survey L} {x y : Cloud}

theorem Seen.project (h : Seen t x) (g : List Mirror) : Seen (t.project g) (x.project g) := by
  obtain ⟨act,b,hb,ok⟩ := h
  exact ⟨act,_,List.mem_map.mpr ⟨b,hb,rfl⟩,project_ok g (t.fits _ act) ok⟩

theorem Observed.project {xs : List Cloud} (h : Observed t xs) (g : List Mirror) :
    Observed (t.project g) (xs.map (Cloud.project g)) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact (h b hb).project g

theorem Seen.dis (hx : Seen t x) (hy : Seen t y) (ne : x.key ≠ y.key) :
    Disjoint (t.pose x.key).openSquare (t.pose y.key).openSquare :=
  t.apart _ hx.1 _ hy.1 ne

theorem Seen.choose {f : Foot → Bool} (hx : Seen t x) (ok : x.data.all fun b =>
    (Foot.ofPatch b).axis.x.pos && f (Foot.ofPatch b)) :
    ∃ (p : Stone) (u : Foot), Places L (t.pose x.key) p ∧ u.Has p ∧ f u := by
  obtain ⟨b,hb,test⟩ := hx.2.select ok
  obtain ⟨pos,test⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨p,hp,m⟩ := horizontal (t.fits _ hx.1) hb pos
  exact ⟨p,_,hp,m,test⟩

def orient (h : Bool) (b : Foot) := if h then b.turn else b
noncomputable def face (h : Bool) (p : Stone) := if h then p.turn else p

theorem orient_ok {b : Foot} {s : Stone} (ok : b.Has s) (h : Bool) :
    (orient h b).Has (face h s) := by
  cases h
  · exact ok
  · exact ok.turn

theorem face_valid {s : Stone} (ok : Valid L s) (h : Bool) : Valid L (face h s) := by
  cases h
  · exact ok
  · exact ok.turn

theorem face_dis {p q : Stone} (ok : Disjoint p.body q.body) (h : Bool) :
    Disjoint (face h p).body (face h q).body := by
  cases h
  · exact ok
  · exact turn_apart ok

def upper (m v : I) (b : Foot) := b.crossing m && v.le (b.level m)
def lower (m v : I) (b : Foot) := b.crossing m && (b.level m).le v

def earlier (h : Bool) (m v : I) (x : Cloud) :=
  x.data.all fun b => (Foot.ofPatch b).axis.x.pos && lower m v (orient h (Foot.ofPatch b))

variable {m v : I} {ξ a : ℝ} {h : Bool}

theorem earlier_sound (hx : Seen t x) (w : m.Has ξ) (mid : v.Has a) (ok : earlier h m v x) :
    ∃ p, Places L (t.pose x.key) p ∧ (face h p).across ξ ∧ (face h p).center ξ ≤ a := by
  obtain ⟨p,b,hp,hb,test⟩ := hx.choose (f:=fun u => lower m v (orient h u)) ok
  obtain ⟨cross,le⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨c,bound⟩ := (orient_ok hb h).probe w cross
  exact ⟨p,hp,c,bound.le mid le⟩

def checkLine (h : Bool) (m v : I) (endKey : Mark) (xs : List Cloud) :=
  decide (xs.length ≤ 2) && decide ((endKey :: xs.map Cloud.key).Nodup) &&
    xs.all (earlier h m v)

theorem line_paid {xs : List Cloud} {p : Stone} {b : Foot}
    (hx : Seen t x) (hp : Places L (t.pose x.key) p) (hb : b.Has p)
    (w : m.Has ξ) (mid : v.Has a) (term : upper m v (orient h b))
    (seen : Observed t xs) (ok : checkLine h m v x.key xs) :
    Paid (face h p) L (xs.length+1) ξ := by
  obtain ⟨c,key⟩ := Bool.and_eq_true_iff.mp term
  obtain ⟨cp,level⟩ := (orient_ok hb h).probe w c
  have high := mid.le level key
  have vp := face_valid hp.good h
  simp only [checkLine,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨size,nd⟩,checked⟩ := ok
  have item (u : Cloud) (hu : u ∈ xs) :=
    earlier_sound (seen u hu) w mid (List.all_eq_true.mp checked u hu)
  cases xs with
  | nil => simpa using row_one vp cp
  | cons y ys =>
    have hy := seen y List.mem_cons_self
    obtain ⟨q,hq,cq,rq⟩ := item y List.mem_cons_self
    have ne : x.key ≠ y.key := fun eq => (List.nodup_cons.mp nd).1
      (List.mem_map.mpr ⟨y,List.mem_cons_self,eq.symm⟩)
    have sep := face_dis (hq.apart hp (hy.dis hx ne.symm)) h
    have vq := face_valid hq.good h
    cases ys with
    | nil => norm_num; exact row_two vq vp cq cp sep (rq.trans high)
    | cons z zs =>
      have eq : zs = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at size; omega)
      subst zs
      have hz := seen z (by simp)
      obtain ⟨r,hr,cr,rr⟩ := item z (by simp)
      simp only [List.map_cons,List.map_nil,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,
        not_or] at nd
      have sep1 := face_dis (hq.apart hr (hy.dis hz nd.2.1)) h
      have sep2 := face_dis (hr.apart hp (hz.dis hx (Ne.symm nd.1.2))) h
      have all := row_three vq (face_valid hr.good h) vp cq cr cp sep1 sep sep2
        (rq.trans high) (rr.trans high)
      norm_num
      exact all

end ConjectureLab.Pack18.Guard
