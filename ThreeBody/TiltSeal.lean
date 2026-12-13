module

public import ThreeBody.TiltSpeed

/-! # Endpoint values from the one-sided motion -/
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

def sealedValue (T : ℝ) (f : ℝ → ℝ) := extendFrom (Ioo 0 T) f

lemma seal_eq {f : ℝ → ℝ} (ht : t ∈ Ico 0 T) (hc : ContinuousOn f (Ico 0 T)) :
    sealedValue T f t = f t :=
  extendFrom_eq (by rw [closure_Ioo (ht.1.trans_lt ht.2).ne]; exact Ico_subset_Icc_self ht)
    ((hc _ ht).mono Ioo_subset_Ico_self)

lemma seal_on {f : ℝ → ℝ} (hc : ContinuousOn f (Ico 0 T)) :
    ContinuousOn (sealedValue T f) (Ico 0 T) := hc.congr fun _ ht => seal_eq ht hc

lemma seal_cont {f : ℝ → ℝ} (hT : 0 < T) (hc : ContinuousOn f (Ico 0 T))
    (hl : ∃ y, Tendsto f (𝓝[<] T) (𝓝 y)) :
    ContinuousOn (sealedValue T f) (Icc 0 T) :=
  continuousOn_Icc_extendFrom_Ioo (hc.mono Ioo_subset_Ico_self)
    ((hc 0 (left_mem_Ico.mpr hT)).tendsto.mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT hT) Ioo_subset_Ico_self)))
    hl.choose_spec

lemma seal_diff {f : ℝ → ℝ} (ht : t ∈ Ioo 0 T) (hc : ContinuousOn f (Ico 0 T))
    (hd : HasDerivAt f a t) : HasDerivAt (sealedValue T f) a t := by
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  exact seal_eq (Ioo_subset_Ico_self hu) hc

lemma finite_change {f g : ℝ → ℝ} (hT : 0 < T) (hc : ContinuousOn f (Ico 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt f (g t) t)
    (hg : ContinuousOn g (Icc 0 T)) : ∃ y, Tendsto f (𝓝[<] T) (𝓝 y) := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hk : 0 < |K|+1 := by positivity
  apply register_end hT (mul_pos hT (sq_pos_of_pos hk))
  intro a b ha hb hab
  have hi : Icc a b ⊆ Ico 0 T := fun _ hu => ⟨ha.trans hu.1,hu.2.trans_lt hb⟩
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope f g hab (hc.mono hi)
    (fun u hu => hd _ ⟨ha.trans_lt hu.1,hu.2.trans hb⟩)
  have hk' := (hK r ⟨ha.trans hr.1.le,hr.2.le.trans hb.le⟩).trans
    ((le_abs_self K).trans (lt_add_one _).le)
  have hx : b-a ≤ T := by linarith only [ha,hb]
  have hv := mul_le_mul_of_nonneg_left hx
    (mul_nonneg (sub_nonneg.mpr hab.le) (sq_nonneg (|K|+1)))
  rw [← (eq_div_iff (sub_pos.mpr hab).ne').mp he,norm_mul,
    Real.norm_of_nonneg (sub_nonneg.mpr hab.le)]
  apply (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (sub_nonneg.mpr hab.le))
    (mul_le_mul_of_nonneg_right hk' (sub_nonneg.mpr hab.le)) 2).trans
  linarith only [hv]

end Far

end ThreeBody.Release
