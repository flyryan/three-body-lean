module

public import ThreeBody.SpatialTuneExample

/-! # The collision classification at fixed speed and at fixed energy -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Shooting.Slow
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt clearance Floor)
open RadialPhase (Leg Frequency Clock lenz pairing instant)
open Tilt (mass initial axis base normal)
variable {D D' : Set ℝ} {Q V P Z : Triple3} {f g : ℝ → Triple3}
  {x y w W U A B C : E} {L v l h θ : ℝ} {p q : ℝ}

namespace Curve
variable {φ : ℝ → ℝ} (H : Curve φ)

/-- A classification indexed by the launch velocity. The same sequence
applies to every maximal solution of each launch. -/
structure Diagram : Prop where
  signs : ∀ n, H.tuned < H.contact n ∧ H.contact n < 0
  order : StrictAnti H.contact
  convergence : Tendsto H.contact atTop (𝓝 H.tuned)
  rate : ∀ᶠ n : ℕ in atTop,
    1/100 ≤ φ H.tuned^3 * ((n:ℝ)+1)^2 * (H.contact n-H.tuned) ∧
      φ H.tuned^3 * ((n:ℝ)+1)^2 * (H.contact n-H.tuned) ≤ 8
  final : ∃ c : ℝ, 0 < c ∧
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^2 * H.finalSpin n) atTop (𝓝 c)
  selected : ∀ k, selects (φ k) k ↔ k = H.tuned
  realized : ∀ k, |k| ≤ 1/100 → ∃ D f τ, H.Catalog k D f τ
  applies : ∀ k, |k| ≤ 1/100 → ∀ D f, MaximalFlight mass initial (Tilt.velocity (φ k) k) D f →
    ∃ τ, H.Catalog k D f τ
  collision : ∀ k D f τ, H.Catalog k D f τ →
    ((∃! t, 0 ≤ t ∧ ¬ Sundman.ordinary (f t)) ↔ k ∈ range H.contact) ∧
    ((∀ t ≥ 0, Sundman.ordinary (f t)) ↔ k ∉ range H.contact)
  misses : ∃ D f e L, Average.Realization (φ H.tuned) H.tuned e D f L

theorem classification : H.Diagram := by
  obtain ⟨F⟩ := H.pull H.result.1
  obtain ⟨L,hL⟩ := Average.realize (H.chosen F)
  exact ⟨fun n => ⟨H.above n,H.negative n⟩,H.ordered,H.accumulates,H.inverse_square,H.coefficient,
    fun _ => H.only,fun _ => H.catalog_exists,fun _ hk _ _ => H.catalog_of_launch hk,
    fun _ _ _ _ C => ⟨H.one_collision C,H.never C⟩,_,_,_,L,hL⟩

theorem fixed_speed (hp : 1 ≤ p) : (constant hp).Diagram := (constant hp).classification

theorem fixed_energy (he : -(2/3) ≤ e) :
    (level he).Diagram ∧
      ∀ k, |k| ≤ 1/100 → mass.energyOf initial (Tilt.velocity (Tilt.adjust e k) k) = e :=
  ⟨(level he).classification,fun _ hk => Enclosures.Tune.energy he hk⟩

end Curve

end Tidal.Shooting.Slow

end ThreeBody.Space
