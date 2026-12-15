module

public import ThreeBody.SpatialSmoothPrice

/-! # A statement in ordinary time with no extra assumptions on the trajectory -/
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

open BoundedPair (lengthAt)
variable (H : Curve φ)

/-- Uniform statements about all maximal physical trajectories. The
enumeration includes ordinary minima and binary contacts. -/
def PhysicalLaw : Prop :=
  ∀ ε > (0:ℝ), ∃ N : ℕ, ∀ᶠ k in 𝓝 H.tuned, |k| < 1/100 ∧
    ∀ D f, MaximalFlight mass Tilt.initial (Tilt.velocity (φ k) k) D f →
      ∃ τ, H.Catalog k D f τ ∧
        (∀ n ≥ N, (quadratic H-ε)*(k-H.contact n)^2 ≤ lengthAt f (τ n) ∧
          lengthAt f (τ n) ≤ (quadratic H+ε)*(k-H.contact n)^2) ∧
        (quadratic H-ε)*(H.margin k)^2 ≤ sInf (lengthAt f '' Ici 0) ∧
          sInf (lengthAt f '' Ici 0) ≤ (quadratic H+ε)*(H.margin k)^2

theorem physical (hv : ContDiffAt ℝ 1 φ H.tuned) : PhysicalLaw H := by
  intro ε he
  obtain ⟨N,hN⟩ := uniform_tail H hv he
  refine ⟨N,?_⟩
  filter_upwards [hN,all_time H hv he,(continuous_abs.tendsto H.tuned).eventually
    (gt_mem_nhds H.aims.small)] with k hn ha hk
  refine ⟨hk,?_⟩
  intro D f run
  have F : Trial (φ k) k D f := ⟨run,H.fast k,hk.le⟩
  obtain ⟨α,hα⟩ := F.exists_ray
  let G : Sweep (φ k) k := ⟨D,f,α,F,hα⟩
  exact ⟨G.date,H.catalog G,fun n h => hn n h G,ha G⟩

/-- Calibrate the accumulation in physical time. The same constants work
for all launches in the limiting parabola. -/
theorem constants (hv : ContDiffAt ℝ 1 φ H.tuned)
    (G : Sweep (φ H.tuned) H.tuned) :
    ∃ e L P : ℝ, Average.Realization (φ H.tuned) H.tuned e G.D G.f L ∧
      0 < L ∧ 0 < P ∧ Tendsto (fun n => G.date n/((n:ℝ)+1)) atTop (𝓝 P) ∧
      Tendsto (fun n : ℕ => ((n:ℝ)+1)^2*(H.contact n-H.tuned)) atTop
        (𝓝 (2*√L/P^2/response H)) := by
  obtain ⟨L,hr⟩ := Average.realize (H.chosen G)
  obtain ⟨P,hp,ht,hc⟩ := calibrated H hv G hr
  exact ⟨_,_,_,hr,hr.positive,hp,ht,hc⟩

end Tidal.Shooting.Slow.Variation

end ThreeBody.Space
