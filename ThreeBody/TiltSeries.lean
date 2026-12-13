module

public import ThreeBody.TiltKernel

/-! # A uniform first-order estimate for the torque on the inner pair -/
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

lemma radial_series (ht : ∀ i, τ i ∈ Icc 0 (D i).T) :
    Expansion L (fun i => (D i).ε)
      (fun i => (D i).ε * radius M ((D i).q (τ i))) 1 0 :=
  ⟨H.scaled_radius ht,H.first_order_radius ht⟩

lemma side_series (ht : ∀ i, τ i ∈ Ioo 0 (D i).T)
    (ha : Tendsto (fun i => ‖x ((D i).q (τ i))‖) L (𝓝 a))
    (hc : Tendsto (fun i => cosine M ((D i).q (τ i))) L (𝓝 c))
    {f : ι → ℝ} (hf : Tendsto f L (𝓝 1))
    (hs : ∀ i, f i ^ 2 = ((D i).ε * radius M ((D i).q (τ i)))^2 +
      (D i).ε * (2 * b * ((D i).ε * radius M ((D i).q (τ i))) *
        ‖x ((D i).q (τ i))‖ * cosine M ((D i).q (τ i)) +
        b^2 * (D i).ε * ‖x ((D i).q (τ i))‖^2)) :
    Expansion L (fun i => (D i).ε) f 1 (b*a*c) := by
  have hi (i) := Ioo_subset_Icc_self (ht i)
  have hr := H.radial_series hi
  have hh := ((((hr.value.const_mul (2*b)).mul ha).mul hc).add
    ((H.thin.const_mul (b^2)).mul (ha.pow 2)))
  have he := hr.sq.add (Expansion.perturb H.thin (fun i => (D i).small) hh)
  apply Expansion.of_sq hf
  convert! he using 1
  · exact funext hs
  all_goals ring

lemma force_series (ht : ∀ i, τ i ∈ Ioo 0 (D i).T) :
    Tendsto (fun i => (torqueCoeff M (D i).ε ((D i).q (τ i)) -
      3*distant M*cosine M ((D i).q (τ i)) -
      3*distant M*asymmetry M/2 * (1-5*cosine M ((D i).q (τ i))^2) *
        ‖x ((D i).q (τ i))‖ * (D i).ε) / (D i).ε) L (𝓝 0) := by
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro U hu
  have W : Remote (U : Filter ι) D := H.thin.mono_left hu
  have hi (i) := Ioo_subset_Icc_self (ht i)
  have hq i := (D i).first.rank _ (Ioo_subset_Ico_self (ht i))
  obtain ⟨a,_,ha⟩ := Oblique.cluster U (lo := 0) (hi := cap M)
    (x := fun i => ‖x ((D i).q (τ i))‖) (by
      filter_upwards [W.control] with i h
      exact ⟨norm_nonneg _,h.radius _ (ht i)⟩)
  obtain ⟨c,_,hc⟩ := Oblique.cluster U (lo := -1) (hi := 1)
    (x := fun i => cosine M ((D i).q (τ i)))
    (Eventually.of_forall fun i => abs_le.mp (cosine_bound M (hq i)))
  exact Expansion.gravity M (fun i => (D i).small)
    (W.side_series ht ha hc (W.scaled_left hi) (fun i => left_square M (hq i) _))
    (W.side_series ht ha hc (W.scaled_right hi) (fun i => right_square M (hq i) _))
    (W.radial_series hi) ha hc

lemma expansion (d : ℝ) (hd : 0 < d) :
    ∀ᶠ i in L, Oblique.Asymmetry (D i).track (distant M) (asymmetry M) d := by
  unfold Oblique.Asymmetry
  apply every_site (fun i => Set.nonempty_Ioo.mpr (D i).first.time)
  intro τ ht
  filter_upwards [Metric.tendsto_nhds.mp (H.force_series ht) d hd] with i hi
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (D i).small,div_lt_iff₀ (D i).small] at hi
  exact hi.le

lemma window [CompleteSpace E] :
    Oblique.Window L (fun i => (D i).track) (strength M) (distant M)
      (cap M) (durationCap M) (asymmetry M) :=
  ⟨strength_pos M,distant_pos M,one_pos.trans_le (cap_bounds M).2.2.2,
    H.tracks,H.thin,H.expansion⟩

end Remote

end Far

end ThreeBody.Release
