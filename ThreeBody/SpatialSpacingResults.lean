module

public import ThreeBody.SpatialSpacingRelative

/-! # The two sides of the limiting launch have different distance laws -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Spacing
open Variation
variable {k l b T s t δ : ℝ}
open Burrau (moment)
open Tilt (mass axis base normal)
open RadialPhase (reaction)
variable {p q r a : ℝ} {φ : ℝ → ℝ}

open BoundedPair (lengthAt)
variable (H : Curve φ)

/-- For a fixed rule, all scales concern the same interval of launches
and the same enumeration of physical minima. -/
structure Asymmetry (c : ℝ) : Prop where
  scales : Laws H c
  below : ∀ {u : ℕ → ℝ}, Tendsto u atTop (𝓝[<] H.tuned) →
    ∀ G : ∀ n, Sweep (φ (u n)) (u n),
      Tendsto (fun n => closest (G n)/(u n-H.tuned)^2) atTop (𝓝 (quadratic H))
  above : ∀ {u : ℕ → ℝ}, Tendsto u atTop (𝓝[>] H.tuned) →
    ∀ G : ∀ n, Sweep (φ (u n)) (u n),
      Tendsto (fun n => closest (G n)/(u n-H.tuned)^2) atTop (𝓝 0)
  ceiling : ∀ ε > (0:ℝ), ∀ᶠ k in 𝓝[>] H.tuned, ∀ G : Sweep (φ k) k,
    closest G / (k-H.tuned)^3 < quadratic H/c+ε
  range : ∀ y : ℝ, (∃ u, Attains H u y) ↔ y ∈ Icc 0 (quadratic H/c)
  rational : ∀ y ∈ Icc 0 (quadratic H/c), ∃ u : ℕ → ℝ,
    Attains H u y ∧ (∀ n, u n ∉ H.spectrum) ∧ ∀ n, ∃ r : ℚ, u n = r
  halfway : ∀ G : ∀ n, Sweep (φ (place H n (1/2))) (place H n (1/2)),
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^2 * (closest (G n)/eventualGap (G n))) atTop (𝓝 1)

theorem description {c : ℝ} (g : Laws H c) : Asymmetry H c := by
  refine ⟨g,fun hu G => left_limit g hu G,fun hu G => right_limit g hu G,
    fun _ he => right_bound g he,?_,fun _ hy => rational_cluster g hy,?_⟩
  · intro y
    constructor
    · rintro ⟨_,hu⟩
      exact upper_cluster g hu
    intro hy
    obtain ⟨u,hu,_⟩ := rational_cluster g hy
    exact ⟨u,hu⟩
  intro G
  convert relative g (u:=fun _ => 1/2) (fun _ => by constructor <;> norm_num)
    tendsto_const_nhds G using 2
  norm_num

theorem asymmetry (hv : ContDiffAt ℝ 1 φ H.tuned) : ∃ c, Asymmetry H c := by
  obtain ⟨c,h⟩ := exists_constant H hv
  exact ⟨c,description H h⟩

theorem fixed_speed (hp : 1 ≤ p) : ∃ c, Asymmetry (Curve.constant hp) c :=
  asymmetry _ contDiffAt_const

theorem fixed_energy {e : ℝ} (he : -(2/3) ≤ e) : ∃ c, Asymmetry (Curve.level he) c :=
  asymmetry _ (energy_rule he (Curve.level he).aims.small)

end Tidal.Shooting.Slow.Spacing

end ThreeBody.Space
