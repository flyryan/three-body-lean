module

public import ThreeBody.OrbitComparison
public import ThreeBody.TiltExistence

/-! # The collision angle and its dimensionless time are unique at a fixed small ratio -/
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

open Oblique
variable [CompleteSpace E]

abbrev HitStarts (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (M : Masses) := {Q : Bodies E // triangle Q ∧ PairHit (landing M Q)}

theorem ready_uniform (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (M : Masses) {U : Set Chart.Point} (N : Chart.Patch M k U) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ Q : Bodies E, triangle Q → ratio M Q = e →
      PairHit (landing M Q) → ∃ D : ReleaseData E M, D.Ready k U ∧ D.ε = e ∧
        D.track.C 0 = cosine M Q ∧ D.T = scaledTime M Q := by
  let L := comap (fun Q : HitStarts E M => ratio M Q.val) (𝓝[>] 0)
  have hz (Q : HitStarts E M) := Q.property.1
  obtain ⟨D,hε,hC,hT,ha,_,_⟩ := normalized_family M hz
  have H : Remote L D := by
    simp only [Remote,hε]
    exact tendsto_comap.mono_right nhdsWithin_le_nhds
  have hb : ∀ᶠ Q in L, (D Q).track.a (D Q).T = 0 := by
    refine Eventually.of_forall fun Q => ?_
    change ‖x ((D Q).q (D Q).T)‖ = 0
    rw [ha,remaining,x,rightGap,Q.property.2.1,sub_self,norm_zero,zero_div]
  obtain ⟨s,hs,hi⟩ := mem_comap.mp (H.ready hb N)
  filter_upwards [hs] with e he Q hq hr hp
  let Z : HitStarts E M := ⟨Q,hq,hp⟩
  have hm : ratio M Z.val ∈ s := hr.symm ▸ he
  exact ⟨D Z,hi (a := Z) hm,(hε Z).trans hr,hC Z,hT Z⟩

theorem binary_unique (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (M : Masses) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ Q V : Bodies E,
      triangle Q → triangle V → ratio M Q = e → ratio M V = e →
      PairHit (landing M Q) → PairHit (landing M V) →
      cosine M Q = cosine M V ∧ scaledTime M Q = scaledTime M V := by
  obtain ⟨K,U,N⟩ := Chart.exists_patch M
  have hK := N.positive.trans_le (allowances M K).1
  have hb := Binary.cutoff_pos (strength_pos M) (distant_pos M) hK
  filter_upwards [ready_uniform E M N,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)]
    with e h hε Q V hq hv he hf hp hu
  obtain ⟨D,⟨C,v,A⟩,hd,hc,ht⟩ := h Q hq he hp
  obtain ⟨D',⟨C',v',B⟩,hd',hc',ht'⟩ := h V hv hf hu
  obtain ⟨σ,R⟩ := A.toFall.sync B.toFall
  have hr := A.equal B R (hd'.trans hd.symm) (hd.trans_lt hε)
  exact ⟨hc.symm.trans (hr.1.trans hc'),ht.symm.trans (hr.2.1.trans ht')⟩

/-- For all positive masses, the binary is attained at exactly one
cosine. Both very flat triangles and nearly perpendicular ones are included. -/
theorem one_angle (A : Axes E) (M : Masses) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃! c : ℝ, |c| < 1 ∧ PairHit (landing M (place A M e c)) := by
  filter_upwards [binary_exists A M one_pos,brackets (switch M-1) (switch M+1),
    binary_unique E M,self_mem_nhdsWithin] with e hb hh hu he
  obtain ⟨k,hk,hq,hr,hp⟩ := hb
  have ha := hh k (Ioo_subset_Icc_self hk)
  refine ⟨e*k,⟨ha,hp⟩,?_⟩
  rintro c ⟨hc,hv⟩
  obtain ⟨ht,hf,hd,_⟩ := placed A M (show 0 < e from he) hc
  exact hd.symm.trans ((hu _ _ ht hq hf hr hv hp).1.trans
    (placed A M he ha).2.2.1)

end Far

end ThreeBody.Release
