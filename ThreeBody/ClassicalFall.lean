module

public import ThreeBody.Sundman

/-! # Classical approaches, with or without an earlier alignment -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Variational (independent)
variable {M : Masses} {F : Gaps} {T a t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

namespace Sundman

omit [InnerProductSpace ℝ E] in
lemma lengths (h : ordinary Q) :
    0 < ‖Q.2.1-Q.1‖ ∧ 0 < ‖Q.2.2-Q.2.1‖ ∧ 0 < ‖Q.2.2-Q.1‖ := by
  have ht := h.2.2
  rw [gap_sum] at ht
  exact ⟨h.1,h.2.1,ht⟩

lemma size_pos (M : Masses) (h : ordinary Q) : 0 < M.spread Q := by
  obtain ⟨ha,hb,hc⟩ := lengths h
  have := M.h₁
  have := M.h₂
  have := M.h₃
  have := M.total_pos
  simp only [Masses.spread,Masses.relative,real_inner_self_eq_norm_sq]
  positivity

omit [InnerProductSpace ℝ E] in
lemma binding_pos (M : Masses) (h : ordinary Q) : 0 < M.binding Q := by
  obtain ⟨ha,hb,hc⟩ := lengths h
  have := M.h₁
  have := M.h₂
  have := M.h₃
  have := M.grav
  unfold Masses.binding
  positivity

/-- Classical Newtonian motion before T, without any assumption about
the number of alignments. All extension properties follow here. -/
theorem classical (ht : 0 < T) (hc : ContinuousOn q (Icc 0 T))
    (hv : Tendsto v (𝓝[>] 0) (𝓝 (v 0)))
    (hg : ∀ t ∈ Ico 0 T, ordinary (q t))
    (hf : (q T).1 = (q T).2.1 ∧ (q T).2.1 = (q T).2.2)
    (hq : ∀ t ∈ Ioo 0 T, HasDerivAt q (v t) t)
    (ha : ∀ t ∈ Ioo 0 T, HasDerivAt v (M.accel (q t)) t) :
    Total M T q v := by
  have cp := hc.mono Ico_subset_Icc_self
  have cv : ContinuousOn v (Ico 0 T) := by
    intro t hu
    rcases hu.1.eq_or_lt with h|h
    · subst t
      exact (continuousWithinAt_Ioi_iff_Ici.mp hv).mono Ico_subset_Ici_self
    exact (ha t ⟨h,hu.2⟩).continuousAt.continuousWithinAt
  have cr : ContinuousOn (fun t => M.binding (q t)) (Ico 0 T) := by
    exact ((continuousOn_const.div (cp.snd.fst.sub cp.fst).norm
      (fun t h => (lengths (hg t h)).1.ne')).add
        (continuousOn_const.div (cp.snd.snd.sub cp.snd.fst).norm
          (fun t h => (lengths (hg t h)).2.1.ne'))).add
      (continuousOn_const.div (cp.snd.snd.sub cp.fst).norm
        (fun t h => (lengths (hg t h)).2.2.ne'))
  refine ⟨ht,hg _ (left_mem_Ico.mpr ht),hc,hv,hf,fun t h => size_pos M (hg t h),
    fun t h => ⟨T,h.2,fun s hs => hg s ⟨h.1.trans hs.1.le,hs.2⟩⟩,
    fun t h _ => hq t h,fun t h _ => ha t h,⟨_,?_,fun _ _ _ => rfl⟩,
    ⟨_,?_,fun _ _ _ => rfl⟩,fun u z => ⟨_,?_,fun _ _ _ => rfl⟩⟩
  · unfold Masses.energyOf Masses.spread Masses.relative
    exact ContinuousOn.sub (by fun_prop) cr
  · unfold Masses.relative
    fun_prop
  unfold Masses.angular Masses.relative components
  fun_prop

theorem of_fall (H : Fall M T q v) : Total M T q v := by
  obtain ⟨F,_⟩ := M.exists_euler
  refine classical H.time H.positions H.velocities ?_ H.finish H.speed H.newton
  intro s hs
  have hh := ((F.triangle_iff _).mpr (H.rank s hs)).regular F.frame
  rw [← F.regular_iff] at hh
  simp only [Gaps.project,F.ux,F.wx] at hh
  exact hh

theorem of_direct {b : E} (H : Collapse M Q b T V) : EventuallyCollides M Q V := by
  obtain ⟨_,q,v,h,rfl,rfl⟩ := H
  exact ⟨T,q,v,of_fall h,rfl,rfl⟩

end Sundman

end ThreeBody
