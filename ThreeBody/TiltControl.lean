module

public import ThreeBody.TiltTide

/-! # Uniform speed and force bounds with no terminal speed restriction -/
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

def lengthCap (M : Masses) := 1+2*Edge.reach M (baseEnergy M)+1
def speedCap (M : Masses) := 2 * allForces M / pairWeight M
def fieldCap (M : Masses) := 1 + 4 * distant M
def cap (M : Masses) := max (max (lengthCap M) (speedCap M)) (fieldCap M)
def durationCap (M : Masses) := timeBound M (baseEnergy M)+1

lemma cap_bounds (M : Masses) :
    lengthCap M ≤ cap M ∧ speedCap M ≤ cap M ∧ fieldCap M ≤ cap M ∧ 1 ≤ cap M := by
  have hb : fieldCap M ≤ cap M := le_max_right _ _
  exact ⟨(le_max_left _ _).trans (le_max_left _ _),(le_max_right _ _).trans (le_max_left _ _),
    hb,(le_add_of_nonneg_right (mul_nonneg (by norm_num) (distant_pos M).le)).trans hb⟩

lemma tidal_bound (M : Masses) (hc : |c| ≤ 1)
    (hf : |a-distant M*(1-3*c^2)| ≤ 1) (hg : |b-3*distant M*c| ≤ 1) :
    |a| ≤ fieldCap M ∧ |b| ≤ fieldCap M := by
  have hd := distant_pos M
  have hx : c^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg c) hc 2
  have hh : |1-3*c^2| ≤ 4 := by rw [abs_le]; constructor <;> linarith only [hx,sq_nonneg c]
  constructor
  · refine (abs_sub_le a (distant M*(1-3*c^2)) 0 |>.trans ?_) |>.trans' (by simp)
    rw [sub_zero,abs_mul,abs_of_pos hd]
    exact (add_le_add hf (mul_le_mul_of_nonneg_left hh hd.le)).trans (by unfold fieldCap; linarith)
  have hb := (abs_sub_le b (3*distant M*c) 0)
  rw [sub_zero,sub_zero,abs_mul,abs_of_pos (show 0 < 3*distant M by positivity)] at hb
  apply hb.trans
  have hz := mul_le_mul_of_nonneg_left hc (show 0 ≤ 3*distant M by positivity)
  unfold fieldCap
  linarith only [hg,hz,hd]

variable {D : ι → ReleaseData E M}
namespace Remote
variable (H : Remote L D)
include H

lemma recoil_bound : ∀ᶠ i in L, ∀ t ∈ Icc 0 (D i).T,
    recoil M ((D i).q t) ∈ Icc 0 (cap M) := by
  apply every_site (fun i => ⟨0,left_mem_Icc.mpr (D i).first.time.le⟩)
  intro τ ht
  filter_upwards [(H.recoil_limit ht).eventually (gt_mem_nhds one_pos)] with i hi
  exact ⟨div_nonneg (mass_pos M).le (sq_nonneg _),
    (show recoil M _ < 1 from hi).le.trans (cap_bounds M).2.2.2⟩

lemma control : ∀ᶠ i in L, Oblique.Control (D i).track (cap M) := by
  filter_upwards [H.separation,H.recoil_bound,H.close 1 one_pos,H.tidal 1 one_pos,
    H.span_limit.eventually (gt_mem_nhds (lt_add_one _))] with i hs hj hg hf ha
  obtain ⟨hl,hv,he,_⟩ := cap_bounds M
  have hb (t : ℝ) (ht : t ∈ Ioo 0 (D i).T) :=
    speed_estimate (D i).first ht (hs _ (Ioo_subset_Icc_self ht)).1.le
      (hs _ (Ioo_subset_Icc_self ht)).2.1.le
  have hw (t : ℝ) (ht : t ∈ Ioo 0 (D i).T) :=
    tidal_bound M (cosine_bound M ((D i).first.rank _ (Ioo_subset_Ico_self ht))) (hf t ht) (hg t ht)
  refine ⟨fun _ ht => ((D i).inner_bound (Ioo_subset_Icc_self ht)).trans
    ((show (D i).span < lengthCap M from ha).le.trans hl),?_,?_,
    fun _ ht => (hw _ ht).1.trans he,fun _ ht => (hw _ ht).2.trans he,
    fun _ ht => hj _ (Ioo_subset_Icc_self ht)⟩
  · intro t ht
    rw [(D i).u_eq (Ioo_subset_Ico_self ht)]
    exact (hb t ht).1.trans hv
  intro t ht
  rw [(D i).H_eq (Ioo_subset_Ico_self ht)]
  exact (hb t ht).2.trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))

end Remote

end Far

end ThreeBody.Release
