module

public import ThreeBody.SpatialWeightUniform

/-! # A full sampling criterion for the escaping family -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Weight
open Variation Spacing Tube Wait MeasureTheory
variable {k l b T s t δ ρ c a z h R ε C : ℝ} {φ w : ℝ → ℝ} {H : Curve φ} {E U : Set ℝ}
variable {μ : Measure ℝ} [IsFiniteMeasure μ]
/-- A single calibrated orbit, an exact test for all admissible sampling
laws, and a different power law from a second atomless draw. -/
structure Sampling (H : Curve φ) (c P L : ℝ) : Prop where
  spacing : Tube.Statistics H c
  clock : Record H P L
  scale : quadratic H*c^2 = L/P^4
  continuous : ∀ w, Density w → Rate H c (draw w) (w H.tuned) ∧
    (0 < w H.tuned → UniformAgreement φ (draw w))
  exact : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℝ), Flat μ H.tuned a → 0 < a →
    (Rate H c μ a ↔ Sparse H μ) ∧ (UniformAgreement φ μ ↔ Sparse H μ) ∧
    (∀ z > (0:ℝ), (Tendsto (fun R => conditional μ φ (byTime φ P L z R) R)
      (𝓝[>] 0) (𝓝 (distribution z)) ↔ Sparse H μ) ∧
      (Tendsto (fun R => conditional μ φ (byCount φ P L z R) R)
      (𝓝[>] 0) (𝓝 (distribution z)) ↔ Sparse H μ)) ∧
    ∀ z ≥ (1:ℝ), Tendsto (fun R => μ.real (pending φ (byTime φ P L (2*z)) R) /
      μ.real (pending φ (byTime φ P L z) R)) (𝓝[>] 0) (𝓝 (1/4))
  counterexample : IsProbabilityMeasure (mixture H) ∧ mixture H intervalᶜ = 0 ∧
    (∀ x, mixture H {x} = 0) ∧ Flat (mixture H) H.tuned 25 ∧ mixture H H.spectrum = 0 ∧
    ¬Sparse H (mixture H) ∧
    (∀ᶠ R : ℝ in 𝓝[>] 0, (mixture H).real (close φ R) ∈
      Icc (25*R^((1:ℝ)/4)) (51*R^((1:ℝ)/4))) ∧
    Tendsto (fun R => conditional (mixture H) φ (within φ 1 R) R) (𝓝[>] 0) (𝓝 1) ∧
    ∀ z > (0:ℝ), Tendsto (fun R => conditional (mixture H) φ (byTime φ P L z R) R)
      (𝓝[>] 0) (𝓝 1)

def Conclusion (H : Curve φ) := ∃ c P L : ℝ, Sampling H c P L

theorem general (H : Curve φ) (hv : ContDiffAt ℝ 1 φ H.tuned) : Conclusion H := by
  obtain ⟨P,L,c,hs,he,hr⟩ := forecast H hv
  have g := hs.scales
  refine ⟨c,P,L,hs,hr,he,?_,?_,mixture_prob H,mixture_support H,mixture_singleton H,
    mixture_flat H,mixture_clear H,fails g,fourth g,first_pass g,
    fun _ hz => concentration g (at_time hr hz)⟩
  · intro w hw
    exact ⟨(hw.agree g).rate g,(hw.agree g).uniform g⟩
  · intro μ _ a ht ha
    exact ⟨criterion g ha.le ht,uniform_iff hr g ht ha,
      fun _ hz => ⟨(at_time hr hz).test g ht ha,(at_count hr hz).test g ht ha⟩,
      fun _ hz => quarter hr g ht ha hz⟩

theorem fixed_speed {p : ℝ} (hp : 1 ≤ p) : Conclusion (Curve.constant hp) :=
  general _ contDiffAt_const

theorem fixed_energy {e : ℝ} (he : -(2/3) ≤ e) : Conclusion (Curve.level he) :=
  general _ (energy_rule he (Curve.level he).aims.small)

end Tidal.Shooting.Slow.Weight

end ThreeBody.Space
