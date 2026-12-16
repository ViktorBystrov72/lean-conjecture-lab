import RemoteSchedule

/-!
# Limits of timed pose tables without intermediate interpolation

Take all functions on the time interval with values in a compact pose
box. The approximating functions may jump. Each fixed inequality on
their oscillation is closed, with a slack that vanishes at the limit.
-/

namespace OrourkeSofa.Remote.Snapshot

open Set Matrix TopologicalSpace Limit CompactFamily Schedule Padded Filter Topology
noncomputable section

def entry (e : ℝ) (p : P) := p 0 ≤ e ∧ start e p

def follows (D : ℕ → ℕ) (e : ℝ) (F : Motion) :=
  ∀ (j : ℕ) s t i, 1 ≤ (j:ℝ)*e ∨ |coord (F s) i-coord (F t) i| ≤ test D j s t e

def loaded (M v e : ℝ) (D : ℕ → ℕ) (B : Compacts P) (F : Motion) :=
  IsConnected (B : Set P) ∧ v/8 ≤ vol B ∧ follows D e F ∧
  (∀ p ∈ B, entry e (applyPose (F 0) ((2:ℝ) • p))) ∧
  (∀ p ∈ B, finish M e (applyPose (F 1) ((2:ℝ) • p))) ∧
  ∀ s, ∀ p ∈ B, room M e (applyPose (F s) ((2:ℝ) • p))

def records (M : ℝ) (R : ℕ) (D : ℕ → ℕ) : Set (ℝ × ℝ) :=
  {z | ∃ B : Compacts P, (B : Set P) ⊆ box ∧
    ∃ F : Motion, (∀ s, F s ∈ boxOf R) ∧ loaded M z.1 z.2 D B F}

variable {X : Type*} [TopologicalSpace X] {p : X → P} {e v : X → ℝ}
  {M : ℝ} {D : ℕ → ℕ} {R : ℕ} {B : X → Compacts P} {F : X → Motion}

theorem all_closed {Y : Type*} {pred : X → Y → Prop}
    (h : ∀ y, IsClosed {x | pred x y}) : IsClosed {x | ∀ y, pred x y} := by
  rw [show {x | ∀ y, pred x y} = ⋂ y, {x | pred x y} by ext; simp]
  exact isClosed_iInter h

theorem room_closed (M : ℝ) (he : Continuous e) (hp : Continuous p) :
    IsClosed {x | room M (e x) (p x)} := by
  have a := (continuous_apply 0).comp hp
  have b := (continuous_apply 1).comp hp
  have c := (continuous_apply 2).comp hp
  have d : Continuous (fun x => 1+e x) := continuous_const.add he
  exact (isClosed_le a d).inter ((isClosed_le he.neg b).inter
    ((isClosed_le b (continuous_const.add he)).inter ((isClosed_le he.neg c).inter
      (((isClosed_le he.neg a).union (isClosed_le b d)).inter
        ((isClosed_le (continuous_const.sub he) b).union (isClosed_le c d))))))

theorem entry_closed (he : Continuous e) (hp : Continuous p) :
    IsClosed {x | entry (e x) (p x)} := by
  have a := (continuous_apply 0).comp hp
  have b := (continuous_apply 1).comp hp
  have c := (continuous_apply 2).comp hp
  have d : Continuous (fun x => 1+e x) := continuous_const.add he
  exact (isClosed_le a he).inter ((isClosed_le a d).inter ((isClosed_le he.neg b).inter
    ((isClosed_le b d).inter ((isClosed_le he.neg c).inter (isClosed_le c d)))))

theorem finish_closed (M : ℝ) (he : Continuous e) (hp : Continuous p) :
    IsClosed {x | finish M (e x) (p x)} := by
  have a := (continuous_apply 0).comp hp
  have b := (continuous_apply 1).comp hp
  have c := (continuous_apply 2).comp hp
  exact (isClosed_le he.neg a).inter ((isClosed_le a (continuous_const.add he)).inter
    ((isClosed_le (continuous_const.sub he) b).inter
      ((isClosed_le b (continuous_const.add he)).inter (isClosed_le he.neg c))))

theorem follows_closed (D : ℕ → ℕ) (he : Continuous e) (hf : Continuous F) :
    IsClosed {x | follows D (e x) (F x)} := by
  refine all_closed fun j => all_closed fun s => all_closed fun t => all_closed fun i => ?_
  have a (u : Time) := (Schedule.coord_cont i).comp ((continuous_apply u).comp hf)
  have b : Continuous (fun x => test D j s t (e x)) := by unfold test; fun_prop
  exact (isClosed_le continuous_const (continuous_const.mul he)).union
    (isClosed_le ((a s).sub (a t)).abs b)

set_option maxHeartbeats 800000 in
theorem loaded_closed (M : ℝ) (D : ℕ → ℕ) (hv : Continuous v) (he : Continuous e)
    (hb : Continuous B) (hf : Continuous F) :
    IsClosed {x | loaded M (v x) (e x) D (B x) (F x)} := by
  have p (s : Time) : Continuous (fun x : X × P => applyPose (F x.1 s) ((2:ℝ) • x.2)) := by
    have g : Continuous (fun x : X × P => F x.1 s) :=
      (continuous_apply s).comp (hf.comp continuous_fst)
    have u : Continuous (fun x : X × P => (2:ℝ) • x.2) := by fun_prop
    exact Opposition.action_cont.comp (g.prodMk u)
  have a : Continuous (fun x : X × P => e x.1) := he.comp continuous_fst
  exact (connected_closed.preimage hb).inter ((volume_closed hb (hv.div_const 8)).inter
    ((follows_closed D he hf).inter ((test_closed hb (entry_closed a (p 0))).inter
      ((test_closed hb (finish_closed M a (p 1))).inter
        (all_closed fun s => test_closed hb (room_closed M a (p s)))))))

theorem box_compact : IsCompact box := by
  have e : box = Icc (0:P) (fun i => (side i:ℝ)) := by
    ext p
    rw [in_box,mem_Icc]
    exact ⟨fun a => ⟨fun i => (a i).1,fun i => (a i).2⟩,fun a i => ⟨a.1 i,a.2 i⟩⟩
  rw [e]
  exact isCompact_Icc

theorem closed (M : ℝ) (R : ℕ) (D : ℕ → ℕ) : IsClosed (records M R D) := by
  have c : IsCompact (boxOf R) := rotations.prod isCompact_Icc
  have a : IsCompact {F : Motion | ∀ s, F s ∈ boxOf R} := isCompact_pi_infinite fun _ => c
  unfold records
  refine project_closed (Compacts.isCompact_subsets_of_isCompact box_compact) ?_
  refine project_closed a ?_
  exact loaded_closed M D continuous_fst.fst.fst continuous_fst.fst.snd
    continuous_fst.snd continuous_snd

theorem read {w : ℝ} (hm : 0 < M) (h : (w,0) ∈ records M R D) : timed M w R D := by
  obtain ⟨C,sub,G,boxG,c,hv,k,a,b,d⟩ := h
  refine ⟨C,sub,c,by change w/8 ≤ vol C at hv; linarith,G,boxG,?_,?_,?_,?_⟩
  · intro j s t i
    exact (k j s t i).resolve_left (by norm_num)
  · rintro _ ⟨p,hp,rfl⟩
    simpa only [entry,start,inlet,neg_zero,add_zero] using
      And.intro (a p hp).1 (a p hp).2.2
  · rintro _ ⟨p,hp,rfl⟩
    simpa only [Padded.finish,outlet,neg_zero,add_zero,sub_zero] using b p hp
  · intro s
    refine ⟨(boxG s).1,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    apply (corridor_iff_pos hm _).mpr
    simpa only [room,Translation.Fits,neg_zero,add_zero,sub_zero] using d s p hp

theorem limit {w : ℝ} {f g : ℕ → ℝ} (hm : 0 < M) (hf : Tendsto f atTop (𝓝 w))
    (hg : Tendsto g atTop (𝓝 0)) (h : ∃ᶠ n in atTop, (f n,g n) ∈ records M R D) :
    timed M w R D :=
  read hm ((closed M R D).mem_of_frequently_of_tendsto h (hf.prodMk_nhds hg))

#print axioms all_closed
#print axioms room_closed
#print axioms entry_closed
#print axioms finish_closed
#print axioms follows_closed
#print axioms loaded_closed
#print axioms box_compact
#print axioms closed
#print axioms read
#print axioms limit

end
end OrourkeSofa.Remote.Snapshot
