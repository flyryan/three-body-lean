module

public import ThreeBody.OrbitChart

/-! # Regularity of the scalar coefficients at the limiting binary -/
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

namespace Chart
variable (M : Masses)

abbrev Values := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
def values (p : Point) : Values := (f M p,sn p,angularTerm M p,W M p,slope M p,bias M p)

lemma side_smooth (b : ℝ) : ContDiffAt ℝ 1 (side b) origin := by
  unfold side distOut gap C
  fun_prop (disch := norm_num [origin])

lemma sn_smooth : ContDiffAt ℝ 1 sn origin := by
  unfold sn C
  fun_prop (disch := norm_num [origin])

lemma angular_smooth : ContDiffAt ℝ 1 (angularTerm M) origin := by
  unfold angularTerm distOut ε
  fun_prop (disch := norm_num [origin])

lemma W_smooth : ContDiffAt ℝ 1 (W M) origin := by
  have hA : ContDiffAt ℝ 1 (A M) origin := side_smooth _
  have hB : ContDiffAt ℝ 1 (B M) origin := side_smooth _
  unfold W outerField centrifugal ε distOut gap C H
  fun_prop (disch := norm_num [A,B,side_zero] <;> norm_num [origin])

lemma G_smooth : ContDiffAt ℝ 1 (G M) origin := by
  have hA : ContDiffAt ℝ 1 (A M) origin := side_smooth _
  have hB : ContDiffAt ℝ 1 (B M) origin := side_smooth _
  unfold G gPart kernel distOut
  fun_prop (disch := norm_num [A,B,side_zero] <;> norm_num [origin])

lemma values_smooth : ContDiffAt ℝ 1 (values M) origin := by
  have hA : ContDiffAt ℝ 1 (A M) origin := side_smooth _
  have hB : ContDiffAt ℝ 1 (B M) origin := side_smooth _
  have hs := sn_smooth
  have hg := G_smooth M
  have hw := W_smooth M
  have hj := angular_smooth M
  unfold values f g directPart slope bias distOut gap C
  fun_prop (disch := norm_num [A,B,side_zero] <;> norm_num [origin])

end Chart

end Far

end ThreeBody.Release
