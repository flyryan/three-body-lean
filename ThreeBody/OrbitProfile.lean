module

public import ThreeBody.OrbitRegular
public import ThreeBody.ObliqueTwelfth

/-! # Exact force profile and a second-order outer-distance estimate for every release -/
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

variable {D : ι → ReleaseData E M} {τ : ι → ℝ}
namespace Remote
variable (H : Remote L D)
include H

lemma centered (d : ℝ) (hd : 0 < d) :
    ∀ᶠ i in L, ∀ t ∈ Ioo 0 (D i).T, |(D i).rOut t-1| ≤ d*(D i).ε^2 := by
  have hh := (((H.thin.const_mul (outerCap M)).mul (H.duration.pow 2))).div_const
    (combined M)
  rw [mul_zero,zero_mul,zero_div] at hh
  filter_upwards [H.displacement,hh.eventually (gt_mem_nhds hd)] with i hi hu t ht
  have hp := (D i).small
  have hg := hi t (Ioo_subset_Icc_self ht)
  rw [ReleaseData.rOut,← (D i).initial,← mul_sub,abs_mul,abs_of_pos hp]
  apply (mul_le_mul_of_nonneg_left hg hp.le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_of_lt hu) (sq_nonneg _))
  exact le_of_eq (by ring)

theorem profiles :
    Oblique.Profiles L (fun i => (D i).track) (distant M) (asymmetry M) := by
  have hm : shareL M - shareR M = 1 := by
    rw [shareL,shareR,← sub_div,sub_neg_eq_add,add_comm]
    exact div_self (combined_pos M).ne'
  refine ⟨shareL M,shareR M,shares M,hm,fun i => (D i).rOut,
    fun i t => (D i).ε * left ((D i).q t),fun i t => (D i).ε * right ((D i).q t),
    Eventually.of_forall ?_,fun d hd => H.centered d hd⟩
  intro i t ht
  have hq := (D i).first.rank _ (Ioo_subset_Ico_self ht)
  exact ⟨mul_nonneg (D i).small.le (norm_nonneg _),mul_nonneg (D i).small.le (norm_nonneg _),
    left_square M hq _,right_square M hq _,rfl⟩

end Remote

end Far

end ThreeBody.Release
