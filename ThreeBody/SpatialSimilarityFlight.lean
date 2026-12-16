module

public import ThreeBody.SpatialSimilarityLaw

/-! # The time and length changes preserve the binary continuation law -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)


namespace Similarity
variable {l : ℝ} {X : Trial t} {Y : Trial s}

lemma time (l t : ℝ) : Tendsto (fun u => l^3*u) (𝓝 t) (𝓝 (l^3*t)) :=
  (continuousAt_const.mul continuousAt_id).tendsto

lemma cross (hl : 0<l) {p q : ℝ → E} (hx : Crossing p q (l^3*t)) :
    Crossing (fun u => (l^2)⁻¹ • p (l^3*u)) (fun u => (l^2)⁻¹ • q (l^3*u)) t := by
  apply Scale.contact (by positivity)
  obtain ⟨hd,d,h₀,h⟩ := hx
  have ht : Tendsto (fun u => l^3*u) (𝓝[≠] t) (𝓝[≠] (l^3*t)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(time _ _).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact fun he => hu (mul_left_cancel₀ (pow_ne_zero 3 hl.ne') he)
  exact ⟨(Uniform.scale_deriv hd.hasDerivAt).differentiableAt,d,h₀,h.comp ht⟩

lemma regular (hl : 0<l) (H : Flight M e D f) (ht : l^3*t ∈ D)
    (ho : Sundman.ordinary (motion l f t)) :
    M.energyOf (motion l f t) (deriv (motion l f) t)=l^2*e ∧
    DifferentiableAt ℝ (motion l f) t ∧
    HasDerivAt (deriv (motion l f)) (M.accel (motion l f t)) t := by
  have hr := (Scale.regular_iff (inv_pos.mpr (pow_pos hl 2)) _).mp ho
  obtain ⟨he,hd,ha⟩ := (H.laws _ ht).regular hr
  have hv := velocity hl hd.hasDerivAt
  refine ⟨by rw [hv.deriv,motion,energy hl,he],hv.differentiableAt,?_⟩
  apply (acceleration hl ha).congr_of_eventuallyEq
  filter_upwards [(time l t).eventually (H.near ht),
    (time l t).eventually (Sundman.ordinary_near (H.laws _ ht).cont hr)] with u hu hv
  exact (velocity hl (hu.regular hv).2.1.hasDerivAt).deriv

lemma laws (hl : 0<l) (H : Flight M e D f) (ht : l^3*t ∈ D) :
    Space.Physical M (l^2*e) (motion l f) t := by
  have h := H.laws _ ht
  refine ⟨?_,((h.cont.tendsto.comp (time l t)).const_smul _),?_,regular hl H ht,?_,?_,?_⟩
  · rw [motion,M.scale_spread]
    exact mul_pos (by positivity) h.apart
  · simp only [motion,center]
    exact (Uniform.scale_deriv h.center.hasDerivAt).differentiableAt.const_smul ((l^2)⁻¹)
  all_goals
    simp only [motion,Scale.triple,←smul_sub,smul_right_inj (show (l^2)⁻¹ ≠ 0 by positivity)]
    intro he
  · exact cross hl (h.first he)
  · exact cross hl (h.second he)
  exact cross hl (h.last he)

theorem flight (hl : 0<l) (H : Flight M e D f) :
    Flight M (l^2*e) ((fun u => l^3*u) ⁻¹' D) (motion l f) :=
  ⟨H.isOpen.preimage (continuous_const.mul continuous_id),
    (Homeomorph.mulLeft₀ (l^3) (pow_ne_zero _ hl.ne')).isPreconnected_preimage.mpr H.interval,
    by simpa using H.origin,fun _ ht => laws hl H ht⟩

end Similarity
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
