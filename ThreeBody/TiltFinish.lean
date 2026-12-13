module

public import ThreeBody.TiltRelease

/-! # Finite endpoint values when all three final distances are positive -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

namespace Far
open Axis
variable {a b c d e h k u l n j z : ℝ} {ι : Type*} {L : Filter ι}

namespace ReleaseData
variable (D : ReleaseData E M)

lemma torque_cont (hc : D.Clear) :
    ContinuousOn (fun t => torque M (D.q t)) (Icc 0 D.T) := by
  have hq := D.first.continuous
  have ha := (hq.snd.fst.sub hq.fst).norm.pow 3
  have hb := (hq.snd.snd.sub hq.fst).norm.pow 3
  have hr := (hb.inv₀ (fun t ht => (pow_pos (hc t ht).2.1 3).ne')).sub
    (ha.inv₀ (fun t ht => (pow_pos (hc t ht).1 3).ne'))
  have hx := D.x_cont
  have hy := D.y_cont
  have hg := (((hx.norm.pow 2).mul (hy.norm.pow 2)).sub
    ((hx.inner (𝕜 := ℝ) hy).pow 2)).sqrt
  exact (continuousOn_const.mul hr).mul hg

lemma H_end (hc : D.Clear) : ContinuousOn D.track.H (Icc 0 D.T) := by
  have hs := D.first.toContact.segment
  exact seal_cont D.first.time hs.continuous.2
    (finite_change D.first.time hs.continuous.2 (fun _ ht => (hs.equations ht).2)
      (D.torque_cont hc))

lemma end_regular (hc : D.Clear) (ha : 0 < D.track.a D.T) : Sundman.ordinary (D.q D.T) := by
  have hm := hc _ (right_mem_Icc.mpr D.first.time.le)
  exact ⟨hm.1,ha,by rw [gap_sum]; exact hm.2.1⟩

lemma u_end [CompleteSpace E] (hc : D.Clear) (ha : 0 < D.track.a D.T) :
    ContinuousOn D.track.u (Icc 0 D.T) := by
  obtain ⟨V,hv⟩ := D.first.toContact.velocity_limit (D.end_regular hc ha)
  have hx := end_tendsto D.first.time D.x_cont
  refine seal_cont D.first.time D.inward_cont ⟨inward (D.q D.T) V,?_⟩
  exact (((hv.snd_nhds.snd_nhds.sub hv.snd_nhds.fst_nhds).inner (𝕜 := ℝ) hx).neg).div hx.norm ha.ne'

lemma angles_end (hc : D.Clear) (ha : 0 < D.track.a D.T) :
    ContinuousOn D.track.C (Icc 0 D.T) ∧ ContinuousOn D.track.S (Icc 0 D.T) := by
  apply D.directions Subset.rfl
  intro t ht
  constructor
  · rcases ht.2.eq_or_lt with he|he
    · subst t
      exact ha
    exact inner_pos (D.first.rank _ ⟨ht.1,he⟩)
  rw [← mu_radius]
  exact mul_pos (combined_pos M) (hc t ht).2.2

end ReleaseData

end Far

end ThreeBody.Release
