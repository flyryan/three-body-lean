module

public import ThreeBody.PairUniform
public import ThreeBody.PowerTime
public import ThreeBody.PowerTide

/-! # The small terms in the force, torque and recoil vanish uniformly -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.EndGap
open ThreeBody.Uniform Cut
variable {M : Masses} {x y a b c h r p v k T S t u d q n : ℝ} {P : Cut.Track} {Y Z : ℝ → ℝ}

def tide (M : Masses) (x y : ℝ) :=
  thirdGM M * (2-x) / ((1-x)^2 * y^3)

lemma tide_exact (D : Sample M) (ht : t ∈ Icc 0 D.T) :
    (pairGM M - D.motion.f t) / D.motion.ε ^ 3 =
      tide M (D.P.x t) (normalized D.P t) * D.motion.a t ^ 3 := by
  have hp := D.fall.small
  have hr := D.fall.rp _ ht
  have hx := sub_pos.mpr (D.fall.inside _ ht).2
  simp only [Sample.motion,pair,tide,gap,pull,normalized]
  field_simp
  ring

variable {ι : Type*} {L : Filter ι} {D : ι → Sample M}

namespace Thin
variable (H : Thin L D)
include H

theorem close (d : ℝ) (hd : 0 < d) :
    ∀ᶠ i in L, Power.Close (D i).motion (pairGM M) (thirdGM M) d := by
  have hf := H.uniform (f := fun z => pull M z.2.1) (v := pairGM M)
    (by unfold pull;fun_prop (disch := norm_num)) (by simp [pull]) hd
  have hg := H.uniform (f := fun z => torque M z.2.1 z.2.2) (v := 3 * thirdGM M)
    (by unfold torque arm;fun_prop (disch := norm_num)) (by simp [torque,arm,mul_comm]) hd
  have hj := H.uniform (f := fun z => recoil M z.2.1 z.2.2 z.1) (v := 0)
    (by unfold recoil arm;fun_prop (disch := norm_num)) (by simp [recoil]) hd
  filter_upwards [hf,hg,hj] with i h₁ h₂ h₃
  intro t ht
  have hi : t ∈ Icc 0 (D i).T := Ioo_subset_Icc_self ht
  refine ⟨h₁ t hi,h₂ t hi,?_⟩
  simpa only [sub_zero] using! h₃ t hi

theorem tidal (d : ℝ) (hd : 0 < d) :
    ∀ᶠ i in L, Power.Tidal (D i).motion (pairGM M) (thirdGM M) d := by
  have hf := H.uniform (f := fun z => tide M z.2.1 z.2.2) (v := 2 * thirdGM M)
    (by unfold tide;fun_prop (disch := norm_num)) (by simp [tide,mul_comm]) hd
  filter_upwards [hf] with i h₁
  intro t ht
  have hi : t ∈ Icc 0 (D i).T := Ioo_subset_Icc_self ht
  have hp : 0 < (D i).motion.a t ^ 3 := pow_pos ((D i).fall.gap_pos hi) _
  rw [tide_exact _ hi,← sub_mul,abs_mul,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_right (h₁ _ hi) hp.le

theorem family : Power.Family L (fun i => (D i).motion) (pairGM M) (thirdGM M)
    (timeBound M (binding M)+1)
    (fun i => Power.tolerance (D i).motion (pairGM M) (thirdGM M)) :=
  Power.family_of_close (pairGM_pos M) (thirdGM_pos M) H.cap H.small H.close

end Thin

end ThreeBody.Release.EndGap
