module

public import ThreeBody.SpatialSmoothClosest

/-! # The exact quadratic coefficient for the all-time infimum -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Variation

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x y v : X} {w η ε δ B K L M R : ℝ} {F : X → X} {z : ℝ → ℝ → X}
  {k l b T s t : ℝ}
open Burrau (moment)
open Tilt (mass axis base normal)
open RadialPhase (reaction)
variable {p q r a : ℝ} {φ : ℝ → ℝ}

variable (H : Curve φ)

/-- Arbitrarily sharp bounds on the infimum of the distance over the entire
physical future. These inequalities include all the zero-margin launches. -/
theorem all_time (hv : ContDiffAt ℝ 1 φ H.tuned) (he : 0 < ε) :
    ∀ᶠ k in 𝓝 H.tuned, ∀ G : Sweep (φ k) k,
      (quadratic H-ε)*(H.margin k)^2 ≤ closest G ∧
      closest G ≤ (quadratic H+ε)*(H.margin k)^2 := by
  obtain ⟨N,hN⟩ := uniform_tail H hv he
  filter_upwards [hN,early H N] with k hk hearly G
  exact ⟨floor_early H G ((sub_le_self _ he.le).trans
    (quadratic_bounds H hv).2) hearly (fun n hn => (hk n hn G).1),
    upper_late H G hearly (fun n hn => (hk n hn G).2)⟩

/-- The exact price of an arbitrarily small launch error. Dividing
requires omission of the contact set and its limit. -/
theorem closest_ratio (hv : ContDiffAt ℝ 1 φ H.tuned)
    {ι : Type} {l : Filter ι} {u : ι → ℝ} (hu : Tendsto u l (𝓝 H.tuned))
    (G : ∀ i, Sweep (φ (u i)) (u i)) (hn : ∀ᶠ i in l, u i ∉ H.spectrum) :
    Tendsto (fun i => closest (G i)/(H.margin (u i))^2) l (𝓝 (quadratic H)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hu.eventually (all_time H hv (by positivity : 0 < ε/2)),hn] with i hi hn
  have hd : 0 < H.margin (u i) :=
    (H.nonnegative _).lt_of_ne (Ne.symm (mt
      (H.compact.isClosed.mem_iff_infDist_zero H.inhabited).mpr hn))
  have hp := sq_pos_of_pos hd
  have ha := (le_div_iff₀ hp).mpr (hi (G i)).1
  have hb := (div_le_iff₀ hp).mpr (hi (G i)).2
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [ha,hb,he]

end Tidal.Shooting.Slow.Variation

end ThreeBody.Space
