module

public import ThreeBody.BrakeClock
public import ThreeBody.FirstLine
public import ThreeBody.ShapeGain

/-! # Releases ending before or exactly at first contact -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

/-- All bodies start at rest. Newton's equations hold as long as
t < T. Positions are continuous through T. The state at T may be a
triangle, a regular lineup, a binary collision or a triple collision.
No terminal velocity or terminal energy measurement is used. -/
structure Contact (M : Masses) (T : ℝ) (q v : ℝ → Bodies E) : Prop where
  time : 0 < T
  rest : v 0 = 0
  continuous : ContinuousOn q (Icc 0 T)
  rank : ∀ t ∈ Ico 0 T, triangle (q t)
  speed : ∀ t ∈ Ico 0 T, HasDerivAt q (v t) t
  newton : ∀ t ∈ Ico 0 T, HasDerivAt v (M.accel (q t)) t

theorem Drop.contact (H : Drop M T q v) : Contact M T q v :=
  ⟨H.time,H.rest,fun t ht => (H.speed t ht).continuousAt.continuousWithinAt,
    fun _ ht => H.rank _ (Ico_subset_Icc_self ht),
    fun _ ht => H.speed _ (Ico_subset_Icc_self ht),
    fun _ ht => H.newton _ (Ico_subset_Icc_self ht)⟩

theorem FirstLine.contact (H : FirstLine M T q v) : Contact M T q v :=
  ⟨H.time,H.rest,fun t ht => (H.speed t ht).continuousAt.continuousWithinAt,H.rank,
    fun _ ht => H.speed _ (Ico_subset_Icc_self ht),
    fun _ ht => H.newton _ (Ico_subset_Icc_self ht)⟩

namespace Contact
variable (H : Contact M T q v)
include H

lemma before (ht : t ∈ Ico 0 T) : ∃ u, t ∈ Icc 0 u ∧ Drop M u q v := by
  obtain ⟨u,hu,hw⟩ := exists_between ht.2
  have hi : Icc 0 u ⊆ Ico 0 T := fun _ h => ⟨h.1,h.2.trans_lt hw⟩
  exact ⟨u,⟨ht.1,hu.le⟩,ht.1.trans_lt hu,H.rest,fun _ h => H.rank _ (hi h),
    fun _ h => H.speed _ (hi h),fun _ h => H.newton _ (hi h)⟩

lemma column_rest (F : Gaps) : Brake.Rest (massColumns F q v) := by
  simp [Brake.Rest,massColumns,H.rest,Gaps.project,Gaps.x,Gaps.y,leftGap,rightGap]

theorem arc (h : M.Represents F) : Brake.Arc F.frame T (massColumns F q v) := by
  have hc : ContinuousOn (fun u => F.project (q u)) (Icc 0 T) := by
    have := H.continuous
    unfold Gaps.project Gaps.x Gaps.y leftGap rightGap
    fun_prop
  refine ⟨H.time,hc.fst,hc.snd,?_,fun u hu => (F.triangle_iff (q u)).mpr (H.rank u hu),?_,
    fun x y => ((H.column_rest F).zero x y).le⟩
  · intro u hu
    obtain ⟨a,ha,K⟩ := H.before hu
    exact K.columns h ha
  intro u hu x y
  obtain ⟨a,ha,K⟩ := H.before hu
  rw [← Masses.angular_eq h]
  exact K.no_spin ha x y

theorem shrinks : StrictAntiOn (fun t => M.spread (q t)) (Icc 0 T) := by
  obtain ⟨F,h⟩ := M.exists_euler
  simp_rw [M.spread_eq h]
  exact (H.arc h).decreasing

theorem inward (ht : t ∈ Ioo 0 T) : M.relative (q t) (v t) < 0 := by
  obtain ⟨F,h⟩ := M.exists_euler
  rw [M.relative_eq h]
  exact (H.arc h).falling ht

end Contact

end ThreeBody.Release
