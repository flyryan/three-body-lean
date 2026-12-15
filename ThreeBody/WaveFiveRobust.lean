module

public import ThreeBody.WaveFiveLengths
public import ThreeBody.WaveFiveMargins

/-! # Explicit finite-distance guarantees after rounding both launch velocities -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Reduce.Five
open Slow _root_.ThreeBody.Space.Tidal.Shooting.Steps MeasureTheory
open Tidal.BoundedPair (lengthAt)
open Tilt (mass initial)
variable {p q k l r t : ℝ} {n : ℕ} {D : Set ℝ} {f : ℝ → Triple3}
open Moments

/-- Every permissible displacement in both initial inputs gives a
flight and the prediction applies to every such flight. -/
def Robust (p k : ℝ) (S : Set ℝ) : Prop :=
  ∀ q l : ℝ, ∀ hq : 1 ≤ q, q ≤ 1+3/10^10 → |q-p| ≤ 3/10^17 → |l-k| ≤ 1/10^18 →
    (∃ D f, MaximalFlight mass initial (Tilt.velocity q l) D f) ∧
    ∀ D f, MaximalFlight mass initial (Tilt.velocity q l) D f →
      Forecast (Curve.constant hq) l D f ∧ minimum f ∈ S

/-- Fractions of the full nominal velocity interval. Every allowed
rounded value is still covered, even for biased or correlated errors. -/
structure Split (p : ℝ) (A B : Set ℝ) : Prop where
  near : A ⊆ rightInterval
  far : B ⊆ rightInterval
  measure : MeasurableSet A ∧ MeasurableSet B
  sizes : volume.real A / volume.real rightInterval = 7106/10^7 ∧
    999/1000 < volume.real B / volume.real rightInterval
  smaller : ∀ k ∈ A, Robust p k (Iio (1/10^34))
  larger : ∀ k ∈ B, Robust p k (Ioi (1/10^34))

lemma robustness (hk : k ∈ interiorLaunches) (S : Set ℝ)
    (h : ∀ q l, ∀ hq : 1 ≤ q, |q-p| ≤ 3/10^17 → |l-k| ≤ 1/10^18 →
      ∀ D f, Forecast (Curve.constant hq) l D f → minimum f ∈ S) : Robust p k S := by
  intro q l hq hu hs he
  have hi := rounded hk he
  obtain ⟨⟨D,f,hf,_⟩,ha⟩ := forecast hq hu hi.1 hi.2
  exact ⟨⟨D,f,hf⟩,fun D f G => ⟨ha D f G,h _ _ hq hs he D f (ha D f G)⟩⟩

theorem robust_sets (hp : 1 ≤ p) (hu : p ≤ 1+3/10^10) :
    ∃ A B, Split p A B := by
  obtain ⟨m,n,h⟩ := levels hp hu
  refine ⟨nearSet (Curve.constant hp) m,farSet (Curve.constant hp) m,
    (near_inside h).trans smaller,fun _ hk => smaller hk.1,
    ⟨measurable_near ..,measurable_far ..⟩,⟨sometimes_near h,usually_far ..⟩,?_,?_⟩
  · intro k hk
    apply robustness (near_inside h hk)
    exact fun q l hq hs he D f hf => near_upper hp hk hq hs he hf
  intro k hk
  apply robustness hk.1
  exact fun q l hq hs he D f hf => far_lower hp h hk hq hs he hf

end Tidal.Shooting.Reduce.Five

end ThreeBody.Space
