module

public import ThreeBody.ObliqueProbe

/-! # Compact comparisons covering the closed range of limiting cosines -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

structure Angle {ι : Type*} (L : Filter ι) (p : ι → Track)
    (s lam K Tmax M c : ℝ) : Prop extends Window L p s lam K Tmax M where
  proper : NeBot L
  range : c ∈ Icc (-1:ℝ) 1
  initial : Tendsto (fun i => (p i).C 0) L (𝓝 c)

structure Pin {ι : Type*} (L : Filter ι) (p : ι → Track) (x : ι → ℝ)
    (s lam K Tmax M c z r h q : ℝ) : Prop extends Angle L p s lam K Tmax M c where
  interior : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T
  q_pos : 0 < q
  a_lim : Tendsto (fun i => (p i).a (x i)) L (𝓝 z)
  c_lim : Tendsto (fun i => (p i).C (x i)) L (𝓝 r)
  ratio_lim : Tendsto (fun i => sineRatio (p i) (x i)) L (𝓝 h)
  Q_lim : Tendsto (fun i => Q (p i) s (x i)) L (𝓝 q)

namespace Window
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {M δ v : ℝ}
variable (A : Window L p s lam K Tmax M)
include A

lemma restrict {l : Filter ι} (hl : l ≤ L) : Window l p s lam K Tmax M :=
  ⟨A.strength,A.grav,A.bound,A.tracks.filter_mono hl,A.thin.mono_left hl,
    fun δ hδ => (A.expansion δ hδ).filter_mono hl⟩

lemma by_angle {y : ι → ℝ} {a : ℝ}
    (hy : ∀ (l : Filter ι) (c : ℝ), l ≤ L → Angle l p s lam K Tmax M c → Tendsto y l (𝓝 a)) :
    Tendsto y L (𝓝 a) := by
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro U hu
  obtain ⟨c,hc,hv⟩ := cluster U (lo := -1) (hi := 1) (x := fun i => (p i).C 0) (by
    filter_upwards [A.band.filter_mono hu] with i N
    exact abs_le.mp (N.on_circle N.start).1)
  exact hy _ c hu ⟨A.restrict hu,inferInstance,hc,hv⟩

lemma thin_pos : ∀ᶠ i in L, 0 < (p i).ε := A.band.mono fun _ N => N.small

lemma cubic {y : ι → ℝ} {D : ℝ}
    (hh : ∀ᶠ i in L, |y i| ≤ (p i).ε^3 * D) :
    Tendsto (fun i => y i / (p i).ε) L (𝓝 0) := by
  have hz : Tendsto (fun i => (p i).ε^2 * D) L (𝓝 0) := by
    simpa using (A.thin.pow 2).mul_const D
  refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (tendsto_const_nhds.squeeze' hz (Eventually.of_forall fun _ => abs_nonneg _) ?_)
  filter_upwards [A.thin_pos,hh] with i hp hv
  rw [Function.comp_apply,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact hv.trans_eq (by ring)

lemma remove_scale {y : ι → ℝ} {b : ℝ}
    (hh : Tendsto (fun i => y i / (p i).ε) L (𝓝 b)) : Tendsto y L (𝓝 0) := by
  have ht := hh.mul A.thin
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [A.thin_pos] with i h
  exact div_mul_cancel₀ _ h.ne'

end Window
namespace Angle
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {M : ℝ}
variable (A : Angle L p s lam K Tmax M c)
include A

lemma by_pin {x y : ι → ℝ} {a : ℝ}
    (hx : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T)
    (hy : ∀ (l : Filter ι) (z r h q : ℝ), l ≤ L →
      Pin l p x s lam K Tmax M c z r h q → Tendsto y l (𝓝 a)) :
    Tendsto y L (𝓝 a) := by
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro U hu
  have B : Angle (U : Filter ι) p s lam K Tmax M c :=
    ⟨A.restrict hu,inferInstance,A.range,A.initial.mono_left hu⟩
  have hi := hx.filter_mono hu
  obtain ⟨z,_,ha⟩ := cluster U (lo := 0) (hi := K) (x := fun i => (p i).a (x i)) (by
    filter_upwards [B.band,hi] with i N ht
    exact ⟨(N.gap _ (Ioo_subset_Ico_self ht)).le,N.radius _ ht⟩)
  obtain ⟨r,_,hc⟩ := cluster U (lo := -1) (hi := 1) (x := fun i => (p i).C (x i)) (by
    filter_upwards [B.band,hi] with i N ht
    exact abs_le.mp (N.on_circle (Ioo_subset_Ico_self ht)).1)
  obtain ⟨h,_,hs⟩ := cluster U (lo := 0) (hi := 2) (x := fun i => sineRatio (p i) (x i)) (by
    filter_upwards [B.sector,hi] with i N ht
    have hv := N.ratio (Ioo_subset_Ico_self ht)
    exact ⟨hv.1.le,hv.2⟩)
  obtain ⟨q,hq,hQ⟩ := cluster U (lo := 1/4) (hi := K + K/(2*s))
    (x := fun i => Q (p i) s (x i)) (by
      filter_upwards [B.stable,hi] with i N ht
      refine ⟨N.Q_floor ht,?_⟩
      have hp := N.strength
      rw [Q,mul_add,mul_one,← mul_div_assoc]
      exact add_le_add (N.radius _ ht) (div_le_div_of_nonneg_right (N.speed _ ht)
        (by positivity)))
  exact hy _ z r h q hu ⟨B,hi,(by norm_num : (0:ℝ)<1/4).trans_le hq.1,ha,hc,hs,hQ⟩

end Angle

end ThreeBody.Release.Oblique
