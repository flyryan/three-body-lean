module

public import ThreeBody.SpatialAnalyticWindowPhysical

/-! # After choosing a date and the gravity, any eight smooth adaptive readings still fail -/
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


namespace Window
open scoped ENNReal NNReal
open Parameters
variable {a₀ : Params} {U₀ : Set Params} {C₀ : ℝ} {ρ : ℝ≥0}

open MeasurementDimension

def IntervalAt (W : Set Params) (G t : ℝ) (F₀ : Parameters.Sensor) (m : ℕ) : Prop :=
  ∃ k∈Sparse.nine, ∃ (out : List ℝ) (a b : ℝ), a<b ∧
    ∀ u∈Icc a b, Parameters.AtValue F₀ W G m out k u t

lemma interval_of_realizes (hr : Realizes U₀ G t)
    (ho : IsOpen U₀) (hu : U₀.Nonempty) (hd : U₀⊆domain)
    {F₀ : Parameters.Sensor} {m : ℕ} (hm : m<9) (hf : Parameters.Regular F₀ U₀) :
    IntervalAt U₀ G t F₀ m := by
  obtain ⟨k,hk,out,c,d,hcd,he⟩ := Parameters.interval hm ho hu hd hf
  refine ⟨k,hk,out,c,d,hcd,?_⟩
  intro u hx
  obtain ⟨x,hx,hh,hc⟩ := he u hx
  obtain ⟨X,hX,h⟩ := hr x hx
  exact ⟨X,hX,by rwa [h],by rwa [h]⟩

/-- The order of the quantifiers allows the policy to be chosen *after*
the launch-to-collision delay and gravity are known. There is a whole
interval of possible answers to one of the nine fixed-order questions. -/
theorem local_interval (ho : IsOpen U₀) (hu : U₀.Nonempty) (hd : U₀⊆domain) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ G : ℝ, 0<G → ∀ (F₀ : Parameters.Sensor) (m : ℕ),
      m<9 → Parameters.Regular F₀ U₀ → IntervalAt U₀ G t F₀ m := by
  obtain ⟨W,hw,hne,hs,hr⟩ := physical ho hu hd
  filter_upwards [hr] with t ht
  intro G hG F₀ m hm hf
  have hw' : Parameters.Regular F₀ W := fun p x hx => hf p x (hs hx)
  obtain ⟨k,hk,out,c,d,hcd,he⟩ :=
    interval_of_realizes (ht G hG) hw hne (hs.trans hd) hm hw'
  refine ⟨k,hk,out,c,d,hcd,?_⟩
  intro u hx
  obtain ⟨X,⟨h₀,h₁,h₂,h₃,h₄,h₅,x,hw,hx⟩,hX⟩ := he u hx
  exact ⟨X,⟨h₀,h₁,h₂,h₃,h₄,h₅,x,hs hw,hx⟩,hX⟩

end Window
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
