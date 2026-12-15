module

public import ThreeBody.SpatialProfilePhysical

/-! # A uniform physical forecast of the deepest visits from the launch error -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Profile
open Variation Spacing Tube Wait
open Depth (Pass)
open BoundedPair (lengthAt)
variable {k l b T s t δ ρ c a z h R ε C D P Q : ℝ} {φ : ℝ → ℝ} {H : Curve φ}
variable {x y N B : ℝ} {i : ℕ → ℕ}
variable {u v w : ℕ → ℝ} {G : ∀ j, Sweep (φ (u j)) (u j)}
variable {p d e : ℝ} {f : ℝ → Triple3}
/-- One calibration controls every threshold, all observation times
and all choices between tied global minima. -/
structure Forecast (H : Curve φ) (c P D : ℝ) : Prop where
  positive : 0 < P ∧ 0 < D
  defined : ∀ k, |k| ≤ 1/100 → ∃ f, launched φ k f
  attained : ∀ k f, launched φ k f → ((∃ t, Steps.Hit f t) ↔ H.tuned < k)
  tuned : ∃ F : Sweep (φ H.tuned) H.tuned,
    H.Catalog H.tuned F.D F.f F.date ∧
    Tendsto (fun n => F.date (n+1)-F.date n) atTop (𝓝 P) ∧
    Tendsto (fun t => t^4*lengthAt F.f t) (Average.minima F.f) (𝓝 D)
  launch : Spacing.Asymmetry H c
  calibration : quadratic H*(c*P^2)^2 = D
  observations : Observation H (c*P^2)
  visits : ∀ b ∈ Ioo (0:ℝ) 1, Episode H (c*P^2) b

def Conclusion (H : Curve φ) := ∃ c P D, Forecast H c P D

theorem general (H : Curve φ) (hv : ContDiffAt ℝ 1 φ H.tuned) : Conclusion H := by
  obtain ⟨F⟩ := H.pull H.result.1
  obtain ⟨L,hr⟩ := Average.realize (H.chosen F)
  obtain ⟨P,hp,ht,g⟩ := Spacing.from_orbit H hv F hr
  have he := Wait.cancel g hp hr.positive rfl
  refine ⟨_,P,L,⟨hp,hr.positive⟩,fun _ hk => realize H hk,?_,
    ⟨F,H.catalog F,?_,hr.minimum⟩,Spacing.description H g,?_,
    observation F ht g hp,fun _ hb => episode F ht g hp hb.1 hb.2⟩
  · intro k f h
    obtain ⟨G,rfl⟩ := identify H h
    exact (Steps.report H G).attained
  · obtain ⟨l,θ,W,d,m,_⟩ := hr.formula
    obtain ⟨phase,T,C,w⟩ := m.phases
    rw [←tendsto_nhds_unique (F.period w) ht]
    exact Spacing.step (Spacing.calendar w)
  rw [mul_pow,←mul_assoc,he,←pow_mul]
  exact div_mul_cancel₀ _ (by positivity)

theorem fixed_speed (hp : 1 ≤ p) : Conclusion (Curve.constant hp) :=
  general _ contDiffAt_const

theorem fixed_energy (he : -(2/3) ≤ e) : Conclusion (Curve.level he) :=
  general _ (energy_rule he (Curve.level he).aims.small)

end Tidal.Shooting.Slow.Profile

end ThreeBody.Space
