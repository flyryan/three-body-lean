module

public import ThreeBody.SpatialParametersVary

/-! # A whole interval of possible values survives any eight smooth adaptive observations -/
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


namespace Parameters
open MeasurementDimension
open Lift.Sparse
variable {a b : Params} {j : Data}

/-- Each query may use any part of the coefficient sequence and depend
arbitrarily on past answers. Its output is a single real number. -/
abbrev Sensor := List ℝ → Coeff → ℝ

def result (F : Sensor) (J : Coeff) (m : ℕ) : List ℝ := answers F J [] m

def Regular (F : Sensor) (U : Set Params) : Prop :=
  Smooth (fun p x => F p (record (data x))) U

/-- The particular case of requesting an arbitrary derivative order.
The policy need not be computable or continuous. -/
def query (policy : List ℝ → ℕ) : Sensor := fun p J => J (policy p)

lemma regular (policy : List ℝ → ℕ) (U : Set Params) : Regular (query policy) U :=
  fun p _ _ => (reading (policy p)).contDiffAt

variable {m : ℕ} {F₀ : Sensor} {U : Set Params}

/-- A full interval of a further coefficient is still possible for a
single common answer history. This works within any open part of the patch. -/
theorem interval (hm : m<9) (ho : IsOpen U) (hu : U.Nonempty) (hd : U⊆domain)
    (hf : Regular F₀ U) :
    ∃ k∈Sparse.nine, ∃ (out : List ℝ) (c d : ℝ), c<d ∧
      ∀ u∈Icc c d, ∃ a∈U, result F₀ (record (data a)) m=out ∧ record (data a) k=u := by
  have h := adaptive m [] (show m < Module.finrank ℝ Params by rwa [dimension]) ho hu hf
  obtain ⟨a,b,g,out,hab,hg,hi,hc,he⟩ := h
  have hU := Set.Infinite.image hi (Ioo_infinite hab)
  have hsub : g '' Ioo a b ⊆ U := hg.image_subset
  obtain ⟨k,hk,x,hx,y,hy,hl⟩ := varying (hsub.trans hd) hU
  refine ⟨k,hk,out,_,_,hl,?_⟩
  have hp := isPreconnected_Ioo.image g hc
  have ht := hp.intermediate_value hx hy (reading k).continuous.continuousOn
  intro u h₁
  obtain ⟨z,hz,rfl⟩ := ht h₁
  refine ⟨z,hsub hz,?_,rfl⟩
  obtain ⟨r,hr,rfl⟩ := hz
  exact (MeasurementDimension.pullback F₀ (fun x : Params => record (data x)) (g r) [] m).symm.trans (he r hr)

end Parameters
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
