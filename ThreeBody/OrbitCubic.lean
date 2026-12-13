module

public import ThreeBody.OrbitProfile
public import ThreeBody.OrbitDecision

/-! # The cubic correction to the unique binary direction -/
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

def bend (M : Masses) := Oblique.location (asymmetry M)
def adjusted (M : Masses) (e c : ℝ) := (c + 7*asymmetry M*e/16)/e^3

lemma bend_pos (hm : M.m₂ < M.m₃) : 0 < bend M := by
  have h := combined_pos M
  have ha : 0 < asymmetry M := div_pos (sub_pos.mpr hm) h
  have hb : asymmetry M < 1 := by
    rw [asymmetry,div_lt_iff₀ h,one_mul,combined]
    linarith [M.h₂]
  have hh : 0 < 6-asymmetry M^2 := by nlinarith
  unfold bend Oblique.location
  positivity

lemma bend_neg (hm : M.m₃ < M.m₂) : bend M < 0 := by
  have h := combined_pos M
  have ha : asymmetry M < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hm) h
  have hb : -1 < asymmetry M := by
    rw [asymmetry,lt_div_iff₀ h,neg_one_mul,combined]
    linarith [M.h₃]
  have hh : 0 < 6-asymmetry M^2 := by nlinarith
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) ha) hh) (by norm_num)

variable [CompleteSpace E] {Z : ι → Bodies E}

theorem binary_adjustment (M : Masses) (hz : ∀ i, triangle (Z i))
    (he : Tendsto (fun i => ratio M (Z i)) L (𝓝 0))
    (hb : ∀ᶠ i in L, PairHit (landing M (Z i))) :
    Tendsto (fun i => adjusted M (ratio M (Z i)) (cosine M (Z i))) L (𝓝 (bend M)) := by
  obtain ⟨D,hε,hC,_,ha,_,_⟩ := normalized_family M hz
  have H : Remote L D := by simp only [Remote,hε]; exact he
  have hh : ∀ᶠ i in L, (D i).track.a (D i).track.T = 0 := by
    filter_upwards [hb] with i hi
    exact (ha i).trans ((binary_gap M (hz i)).mpr hi.1)
  simpa only [adjusted,Oblique.offset,ReleaseData.track,hC,hε,bend]
    using H.window.cubic_binary H.profiles hh

theorem uniform_bend (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (M : Masses) (hd : 0 < d) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ Q : Bodies E, triangle Q → ratio M Q = e →
      PairHit (landing M Q) → |adjusted M e (cosine M Q) - bend M| < d := by
  let L := comap (fun Q : HitStarts E M => ratio M Q.val) (𝓝[>] 0)
  have hm : Tendsto (fun Q : HitStarts E M => ratio M Q.val) L (𝓝 0) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have ht := binary_adjustment M (fun Q : HitStarts E M => Q.property.1) hm
    (Eventually.of_forall fun Q => Q.property.2)
  obtain ⟨s,hs,hi⟩ := mem_comap.mp (Metric.tendsto_nhds.mp ht d hd)
  filter_upwards [hs] with e he Q hq hr hp
  let Z : HitStarts E M := ⟨Q,hq,hp⟩
  have hh : dist (adjusted M (ratio M Q) (cosine M Q)) (bend M) < d :=
    hi (a := Z) (show ratio M Q ∈ s from hr.symm ▸ he)
  rwa [Real.dist_eq,hr] at hh

theorem cubic (A : Axes E) (M : Masses) :
    Tendsto (fun e => (binaryAngle A M e - e * switch M)/e^3)
      (𝓝[>] (0:ℝ)) (𝓝 (bend M)) := by
  apply Metric.tendsto_nhds.mpr
  intro d hd
  filter_upwards [uniform_bend E M hd,angle_spec A M,self_mem_nhdsWithin] with e hu hs he
  have hp := placed A M (show 0 < e from he) hs.1
  have h := hu _ hp.1 hp.2.1 hs.2.1
  rw [hp.2.2.1,adjusted] at h
  rw [Real.dist_eq,switch,show binaryAngle A M e - e * (-(7 * asymmetry M) / 16) =
    binaryAngle A M e + 7*asymmetry M*e/16 by ring]
  exact h

end Far

end ThreeBody.Release
