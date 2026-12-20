module

public import ThreeBody.NoReturn
public import Drive.Clock

@[expose] public section
noncomputable section
namespace Drive
open Set Filter Real
open scoped Topology RealInnerProductSpace
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Tidal.Passage
open ThreeBody.Space.Tidal.Scattering ThreeBody.Space.Burrau
open ThreeBody.Release
open Seven (masses)
open Ephem
variable {M : Masses} {Q V P Z : Triple3} {f : ℝ → Triple3} {D : Set ℝ}
  {a b c d e k s t T u v l h r p q x y σ ε θ θ₀ : ℝ} {i j : ℕ}

variable {g : ℝ → ℝ}

structure Passage (g:ℝ→ℝ) (a b t:ℝ):Prop where
  interior : t∈Ioo a b
  zero : g t=0
  before : ∀ u∈Ico a t,0<g u
  after : ∀ u∈Ioc t b,g u<0

/-- Every zero in the interval is crossed in the same direction. -/
lemma no_back (hc:ContinuousOn g (Icc a b))
    (h:∀ w∈Icc a b,g w=0 → ∃ d<0,HasDerivAt g d w)
    (hz:g a≤0) (hb:a<b):g b<0:=by
  by_contra! hg
  have u:∃ m∈Ico a b,g m<0:=by
    rcases hz.lt_or_eq with n|z
    · exact ⟨a,left_mem_Ico.mpr hb,n⟩
    obtain ⟨d,hd,w⟩:=h a (left_mem_Icc.mpr hb.le) z
    have hh : ∀ᶠ m in 𝓝[>] a, m∈Ico a b ∧ g m < 0 := by
      filter_upwards [Ioo_mem_nhdsGT hb,
        (w.tendsto_slope.mono_left (nhdsGT_le_nhdsNE a)).eventually
          (gt_mem_nhds hd)] with m hm hw
      refine ⟨⟨hm.1.le,hm.2⟩,?_⟩
      rw [slope_def_field,z,sub_zero,div_lt_iff₀ (sub_pos.mpr hm.1),zero_mul] at hw
      exact hw
    exact hh.exists
  obtain ⟨m,hm,hn⟩:=u
  obtain ⟨w,hw,he,_,hd⟩:=first_upcrossing hm.2 hn hg
    (hc.mono (Icc_subset_Icc_left hm.1))
  obtain ⟨d,hd',hw'⟩:=h w ⟨hm.1.trans hw.1.le,hw.2⟩ he
  exact hd'.not_ge (hd _ hw')

lemma cross (hc:ContinuousOn g (Icc a b))
    (h:∀ w∈Icc a b,g w=0 → ∃ d<0,HasDerivAt g d w)
    (ha:0<g a) (hb:g b<0) (h₀:a<b):
    ∃ t,Passage g a b t:=by
  obtain ⟨t,ht,he⟩:=intermediate_value_Icc' h₀.le hc
    (show 0∈Icc (g b) (g a) from ⟨hb.le,ha.le⟩)
  refine ⟨t,⟨ht.1.lt_of_ne (fun q=>ha.ne (he.symm.trans (congrArg g q.symm))),
    ht.2.lt_of_ne (fun q=>hb.ne (by rw [←q,he]))⟩,he,?_,?_⟩
  · intro u hu
    have i:Icc u t⊆Icc a b:=Icc_subset_Icc hu.1 ht.2
    by_contra! hz
    exact he.not_lt (no_back (hc.mono i) (fun _ hw=>h _ (i hw)) hz hu.2)
  intro u hu
  have i:Icc t u⊆Icc a b:=Icc_subset_Icc ht.1 hu.2
  exact no_back (hc.mono i) (fun _ hw=>h _ (i hw)) he.le hu.1

end Drive
