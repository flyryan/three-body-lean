module

public import ThreeBody.TiltFinish

/-! # The five scalar equations follow from Newton's equations -/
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

lemma impulse_deriv (ht : t ∈ Ioo 0 D.T) :
    HasDerivAt D.track.H (D.ε^3 * torqueCoeff M D.ε (D.q t) *
      ‖x (D.q t)‖^2 * sine M (D.q t)) t := by
  have hs := D.first.toContact.segment
  rw [← torque_eq M (D.first.rank _ (Ioo_subset_Ico_self ht)) D.small]
  exact seal_diff ht hs.continuous.2 (hs.equations ht).2

theorem law [CompleteSpace E] (hc : D.Clear) : Oblique.Law D.track (strength M) := by
  obtain ⟨hC,hS⟩ := D.directions Ico_subset_Icc_self (fun t ht =>
    ⟨inner_pos (D.first.rank t ht),outer_pos M (D.first.rank t ht)⟩)
  have hz := left_mem_Ico.mpr D.first.time
  refine ⟨D.small,D.first.time,D.x_cont.norm,seal_on D.inward_cont,
    seal_on D.first.toContact.segment.continuous.2,hC,hS,
    fun _ ht => inner_pos (D.first.rank _ ht), fun _ ht => angle M (D.first.rank _ ht),
    fun _ ht => sine_pos M (D.first.rank _ ht),D.unit,?_,?_,?_,?_,?_,
    fun _ ht => D.impulse_deriv ht,?_,?_⟩
  · rw [D.u_eq hz,D.first.rest]
    simp [inward,x,rightGap]
  · rw [D.H_eq hz,D.first.rest]
    simp [impulse,momentum,Axis.turn,x,rightGap]
  · intro ha
    exact ⟨D.u_end hc ha,D.H_end hc,(D.angles_end hc ha).1,(D.angles_end hc ha).2,
      zero_sine M D.first.line⟩
  · intro t ht
    rw [D.u_eq (Ioo_subset_Ico_self ht)]
    exact gap_deriv D.first (Ioo_subset_Ico_self ht)
  · intro t ht
    rw [D.H_eq (Ioo_subset_Ico_self ht)]
    exact seal_diff ht D.inward_cont (radial_deriv D.first D.small ht)
  · intro t ht
    rw [D.H_eq (Ioo_subset_Ico_self ht)]
    exact (direction_deriv D.first ht).1
  intro t ht
  rw [D.H_eq (Ioo_subset_Ico_self ht)]
  exact (direction_deriv D.first ht).2

end ReleaseData

end Far

end ThreeBody.Release
