module

public import ThreeBody.SpatialEscapePropagation

/-! # Escape and confinement from one observation at any energy -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Endpoint
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R α β l m h γ : ℝ} {n i : ℕ}

open Flyout (left right left_pos right_pos outerMass outer_pos)
open Detection (rho innerRadius outerRadius positive_gravity)
open Ejection (separation radialSpeed radialAccel jacobi force Journey)

/-- Quantitative conclusion all along the future ray. The variables are
regular even if the two inner bodies meet. -/
structure Exit (M : Masses) (D : Set ℝ) (f : ℝ → Triple3) (T L v : ℝ) : Prop where
  full : Ici T ⊆ D
  length : 0 < L
  speed : 0 < v
  initial : heavy M*L < rho M f T
  pair : ∀ t ≥ T, innerRadius (f t) < L
  away : ∀ t ≥ T, rho M f T + v*(t-T) ≤ rho M f t
  pace : ∀ t ≥ T, v < radialSpeed M f t
  bounds : ∀ t ≥ T, v^2 ≤ score M L f t

lemma Exit.apart (i : Exit M D f T L v) (ht : T ≤ t) :
    rho M f T-heavy M*L+v*(t-T) ≤ separation (f t) := by
  have hg := i.away t ht
  have hh : Band M L (f t) := ⟨(i.pair t ht).le,
    i.initial.trans_le ((le_add_of_nonneg_right
      (mul_nonneg i.speed.le (sub_nonneg.mpr ht))).trans hg)⟩
  have hc : rho M f t - heavy M*L ≤ separation (f t) := hh.clear
  linarith only [hc,hg]

lemma Exit.ejected (i : Exit M D f T L v) : Ejection.Ejected D f := by
  refine ⟨max T (2*T),v/2,div_pos i.speed two_pos,fun t ht =>
    i.full (le_trans (le_max_left T _) ht),?_⟩
  intro t ht
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp ht
  linarith only [i.apart h₁,i.initial,mul_le_mul_of_nonneg_left h₂ i.speed.le]

namespace Certificate
variable (c₀ : Certificate M e L f T) (H : Journey M e D f) (hT : T ∈ D)
include c₀ H hT

lemma complete : ¬ BddAbove D := by
  intro hb
  obtain ⟨x,hx⟩ := H.endpt hb
  obtain ⟨u,h₁,h₂⟩ := (eventually_mem_nhdsWithin.and
    (eventually_mem_set.mpr (H.isOpen.mem_nhds hT) |>.filter_mono
      (nhdsWithin_le_nhds (s := Ioi T)))).exists
  have hh : T < sSup D := lt_of_lt_of_le h₁ (le_csSup hb h₂)
  have hz : Tendsto (rho M f) (𝓝[<] (sSup D)) (𝓝 0) := by
    unfold rho
    simpa only [Function.comp_def,Flyout.offset,pair,diag,sub_self,norm_zero,
      smul_zero] using ((Flyout.offset_cont M).norm.tendsto _).comp hx
  obtain ⟨s,hs,hn⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hh)).and
    (hz.eventually (gt_mem_nhds (show 0 < rho M f T from c₀.initial.radius)))).exists
  obtain ⟨r,hr,hsr⟩ := exists_lt_of_lt_csSup (show D.Nonempty from ⟨T,hT⟩) hs.2
  have hd := H.interval.Icc_subset hT hr (show s ∈ Icc T r from ⟨hs.1.le,hsr.le⟩)
  obtain ⟨v,hv,he⟩ := c₀.speed
  have hm := (c₀.forward H.toFlight hT hd hs.1.le hv he.le).2.1
  exact hn.not_ge ((le_add_of_nonneg_right
    (mul_nonneg hv.le (sub_nonneg.mpr hs.1.le))).trans hm)

theorem exit : ∃ v, v^2 = score M L f T ∧ Exit M D f T L v := by
  obtain ⟨v,hv,he⟩ := c₀.speed
  have full : Ici T ⊆ D := by
    intro t ht
    obtain ⟨s,hs,hst⟩ := not_bddAbove_iff.mp (c₀.complete H hT) t
    exact H.interval.Icc_subset hT hs ⟨ht,hst.le⟩
  have hf (t : ℝ) (ht : T ≤ t) :=
    c₀.forward H.toFlight hT (full ht) ht hv he.le
  exact ⟨v,he,full,c₀.length,hv,Test.outside c₀,fun t ht => (hf t ht).1,
    fun t ht => (hf t ht).2.1,fun t ht => (hf t ht).2.2.1,
    fun t ht => he.le.trans (hf t ht).2.2.2⟩

theorem escape : Ejection.Ejected D f := by
  obtain ⟨_,_,i⟩ := c₀.exit H hT
  exact i.ejected

end Certificate

end Tidal.Endpoint

end ThreeBody.Space
