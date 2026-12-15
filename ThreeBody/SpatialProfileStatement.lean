module

public import ThreeBody.SpatialProfileQuarter

/-! # Statements directly in terms of velocities, times and physical separation -/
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
open Tidal.Shooting.Tilt (mass initial)

/-- Every maximal motion with the prescribed initial data. -/
def launched (φ : ℝ → ℝ) (k : ℝ) (f : ℝ → Triple3) :=
  |k| ≤ 1/100 ∧ ∃ D, MaximalFlight mass initial (Tilt.velocity (φ k) k) D f

lemma realize (H : Curve φ) (hk : |k| ≤ 1/100) : ∃ f, launched φ k f := by
  obtain ⟨G⟩ := H.pull hk
  exact ⟨G.f,hk,_,G.trial.run⟩

lemma identify (H : Curve φ) (hf : launched φ k f) :
    ∃ G : Sweep (φ k) k, G.f = f := by
  obtain ⟨hk,_,he⟩ := hf
  obtain ⟨G,_,h⟩ := Steps.from_launch H hk he
  exact ⟨G,h⟩

lemma family (H : Curve φ) {f : ℕ → ℝ → Triple3} (hf : ∀ j, launched φ (u j) (f j)) :
    ∃ G : ∀ j, Sweep (φ (u j)) (u j), (fun j => (G j).f) = f := by
  choose G h using fun j => identify H (hf j)
  exact ⟨G,funext h⟩

/-- All times, on either side of the tuned launch. -/
structure Observation (H : Curve φ) (a : ℝ) : Prop where
  window : ∀ {u v : ℕ → ℝ} {f : ℕ → ℝ → Triple3},
    (∀ j, launched φ (u j) (f j)) → Tendsto u atTop (𝓝 H.tuned) →
    Tendsto v atTop atTop →
    Tendsto (fun j => residual (quadratic H) a (u j-H.tuned) (v j) (low (f j) (v j)))
      atTop (𝓝 0)
  deep : ∀ {u v : ℕ → ℝ} {f : ℕ → ℝ → Triple3},
    (∀ j, launched φ (u j) (f j)) → Tendsto u atTop (𝓝[≠] H.tuned) →
    (∀ᶠ j in atTop, 0 ≤ v j) →
    Tendsto (fun j => lengthAt (f j) (v j)/(u j-H.tuned)^2) atTop (𝓝 0) →
    Tendsto u atTop (𝓝[>] H.tuned) ∧ Tendsto v atTop atTop ∧
      Tendsto (fun j => (u j-H.tuned)*(v j)^2) atTop (𝓝 a)
  closest : ∀ {u v : ℕ → ℝ} {f : ℕ → ℝ → Triple3},
    (∀ j, launched φ (u j) (f j)) → Tendsto u atTop (𝓝[>] H.tuned) →
    (∀ᶠ j in atTop, Steps.Hit (f j) (v j)) →
    Tendsto (fun j => √(u j-H.tuned)*v j) atTop (𝓝 (√a))

end Tidal.Shooting.Slow.Profile

end ThreeBody.Space
