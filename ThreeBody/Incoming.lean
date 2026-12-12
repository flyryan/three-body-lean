module

public import ThreeBody.Positions

/-! # A physical direct fall determines a reduced flight in reverse time -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Variational (independent)

variable {M : Masses} {F : Gaps} {T t : ℝ}

variable {q v : ℝ → Bodies E}

/-- A trajectory in ordinary physical time. The positions at time 0 are
the prescribed triangle. At time T all three limiting positions coincide.
Only the regular initial velocities are required to have finite limits. -/
structure Fall (M : Masses) (T : ℝ) (q v : ℝ → Bodies E) : Prop where
  time : 0 < T
  positions : ContinuousOn q (Icc 0 T)
  velocities : Tendsto v (𝓝[>] 0) (𝓝 (v 0))
  rank : ∀ t ∈ Ico 0 T, triangle (q t)
  finish : (q T).1 = (q T).2.1 ∧ (q T).2.1 = (q T).2.2
  speed : ∀ t ∈ Ioo 0 T, HasDerivAt q (v t) t
  newton : ∀ t ∈ Ioo 0 T, HasDerivAt v (M.accel (q t)) t

/-- A triple of initial velocities in physical coordinates, with a
specified center-of-mass velocity. -/
def Collapse (M : Masses) (Q : Bodies E) (b : E) (T : ℝ) (V : Bodies E) :=
  M.center V = b ∧ ∃ q v, Fall M T q v ∧ q 0 = Q ∧ v 0 = V

namespace Reverse

lemma inside (ht : t ∈ Ioo 0 T) : T-t ∈ Ioo 0 T :=
  ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩

lemma interval : MapsTo (fun s => T-s) (Icc 0 T) (Icc 0 T) :=
  fun _ h => ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩

lemma left (T : ℝ) : Tendsto (fun s => T-s) (𝓝[<] T) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using (tendsto_const_nhds (x := T)).sub (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[<] T) (𝓝 T))
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact sub_pos.mpr hs

lemma right (T : ℝ) : Tendsto (fun s => T-s) (𝓝[>] 0) (𝓝[<] T) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using (tendsto_const_nhds (x := T)).sub (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact sub_lt_self T hs

lemma speed {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : ℝ → A} {u : A} (h : HasDerivAt f u (T-t)) :
    HasDerivAt (fun s => f (T-s)) (-u) t := by
  simpa only [Function.comp_def,neg_smul,one_smul] using
    h.scomp t ((hasDerivAt_id' t).const_sub T)

end Reverse

namespace Fall

def outward (F : Gaps) (T : ℝ) (q v : ℝ → Bodies E) : Path E :=
  ⟨fun s => (F.project (q (T-s))).1,fun s => (F.project (q (T-s))).2,
    fun s => -(F.project (v (T-s))).1,fun s => -(F.project (v (T-s))).2⟩

variable (H : Fall M T q v)
include H

lemma contact (F : Gaps) : F.project (q T) = (0,0) := by
  simp [Gaps.project,Gaps.x,Gaps.y,leftGap,rightGap,H.finish.1,H.finish.2]

theorem flight (h : M.Represents F) : Flight F.frame T (outward F T q v) := by
  have hc := F.project_cont.comp_continuousOn
    (H.positions.comp (continuous_const.sub continuous_id).continuousOn Reverse.interval)
  have hv := (F.project_cont.tendsto (v 0)).comp (H.velocities.comp (Reverse.left T))
  have hr (s : ℝ) (hs : s ∈ Ioc 0 T) :
      independent (outward F T q v |>.x s) (outward F T q v |>.y s) :=
    (F.triangle_iff _).mpr (H.rank _ ⟨sub_nonneg.mpr hs.2,sub_lt_self T hs.1⟩)
  refine ⟨H.time,by simp [outward,H.contact F],by simp [outward,H.contact F],
    hc.fst,hc.snd,?_,?_,?_,hr⟩
  · simp only [outward,sub_self]
    exact hv.fst_nhds.neg
  · simp only [outward,sub_self]
    exact hv.snd_nhds.neg
  intro s hs
  have hq := Reverse.speed (F.project_deriv (H.speed _ (Reverse.inside hs)))
  have ha := Reverse.speed (F.project_deriv (H.newton _ (Reverse.inside hs)))
  rw [M.project_accel h] at ha
  refine ⟨Variational.safe_zero ((hr _ (Ioo_subset_Ioc_self hs)).regular _),
    hq.fst,hq.snd,?_,?_⟩
  · rw [F.frame.matrix_zero]
    have hh : HasDerivAt (fun t => (F.project (v (T-t))).1) _ s := ha.fst
    simp only [Prod.fst_neg,neg_neg] at hh
    exact hh.neg
  rw [F.frame.matrix_zero]
  have hh : HasDerivAt (fun t => (F.project (v (T-t))).2) _ s := ha.snd
  simp only [Prod.snd_neg,neg_neg] at hh
  exact hh.neg

end Fall

theorem Collapse.project {Q V : Bodies E} {b : E}
    (H : Collapse M Q b T V) (h : M.Represents F) :
    DirectLaunch F.frame (F.project Q).1 (F.project Q).2 T (F.project V) := by
  obtain ⟨_,q,v,H,rfl,rfl⟩ := H
  exact ⟨_,H.flight h,by simp [Fall.outward],by simp [Fall.outward],by simp [Fall.outward]⟩

end ThreeBody
