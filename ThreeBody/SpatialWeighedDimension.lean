module

public import ThreeBody.SpatialWeighedRecord

/-! # Fewer adaptive queries leave an interval of possible readings -/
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


namespace Weighed
open Sparse
variable {j : Data} {X Y Z : Trial t} {R' ℓ' : ℝ}
open MeasurementDimension
open Parameters (Sensor result query)
variable {r₀ : Prior} {m : ℕ} {F₀ : Sensor}
namespace Prior
variable {u₀ v₀ : Prior}

variable {x₀ y₀ : u₀.Point}
variable {U₀ : Set u₀.Point}


theorem varying (hl : 0<ℓ) (hk : ℓ^3=9*gm M/2) (hd : U₀⊆u₀.region M)
    (hu : U₀.Infinite) :
    ∃ k∈u₀.rows, ∃ x∈U₀, ∃ y∈U₀, record (u₀.datum M ℓ x) k<record (u₀.datum M ℓ y) k := by
  by_contra! h
  have hj : InjOn (fun x => signs u₀ (u₀.datum M ℓ x)) U₀ := by
    intro x hx y hy hs
    obtain ⟨ha,hb⟩ := actual hl hk (hd hx)
    obtain ⟨hc,he⟩ := actual hl hk (hd hy)
    have hp : Pair u₀ (u₀.datum M ℓ x) (u₀.datum M ℓ y) := by
      refine ⟨ha,hc,known hl (hd hx),known hl (hd hy),⟨_,_,_,_,_,hb,he⟩,?_⟩
      intro k h₀
      have hh : k≤20 := (u₀.higher h₀).trans (by decide)
      rw [←ha.low hh,←hc.low hh]
      exact le_antisymm (h k h₀ y hy x hx) (h k h₀ x hx y hy)
    exact injective (hd hx) (hd hy) (hp.recover hs)
  exact hu (Set.Finite.of_injOn (mapsTo_univ _ _) hj (Set.finite_univ))

def Smoothly (M : Masses) (ℓ : ℝ) (u₀ : Prior) (F₀ : Sensor) :=
  Smooth (fun p x => F₀ p (record (u₀.datum M ℓ x))) (u₀.region M)

lemma order_smooth (policy : List ℝ → ℕ) :
    u₀.Smoothly M ℓ (query policy) := fun p _ hx => reading hx (policy p)

/-- The chosen order may depend on all the answers already seen.
A continuously differentiable scalar function is also allowed at each
step, provided it is smooth in the free coordinates for fixed answers. -/
theorem interval (hl : 0<ℓ) (hk : ℓ^3=9*gm M/2) (ho : IsOpen U₀)
    (hu : U₀.Nonempty) (hd : U₀⊆u₀.region M)
    (hm : m<u₀.rows.length) (hf : u₀.Smoothly M ℓ F₀) :
    ∃ k∈u₀.rows, ∃ (out : List ℝ) (c d : ℝ), c<d ∧
      ∀ v∈Icc c d, ∃ x∈U₀, result F₀ (record (u₀.datum M ℓ x)) m=out ∧
        record (u₀.datum M ℓ x) k=v := by
  have hs : Smooth (fun p x => F₀ p (record (u₀.datum M ℓ x))) U₀ :=
    fun p x hx => hf p x (hd hx)
  obtain ⟨a,b,g,out,hab,hg,hi,hc,he⟩ :=
    adaptive m [] (show m<Module.finrank ℝ u₀.Point by rwa [dim]) ho hu hs
  have hU := Set.Infinite.image hi (Ioo_infinite hab)
  have hsub : g '' Ioo a b ⊆ U₀ := hg.image_subset
  obtain ⟨k,hk',x,hx,y,hy,hh⟩ := varying hl hk (hsub.trans hd) hU
  refine ⟨k,hk',out,_,_,hh,?_⟩
  have hp := isPreconnected_Ioo.image g hc
  have hv : ContinuousOn (fun z => record (u₀.datum M ℓ z) k) (g '' Ioo a b) :=
    fun z hz => (reading (hd (hsub hz)) k).continuousAt.continuousWithinAt
  intro u h₁
  obtain ⟨z,hz,rfl⟩ := hp.intermediate_value hx hy hv h₁
  refine ⟨z,hsub hz,?_,rfl⟩
  obtain ⟨r,hr,rfl⟩ := hz
  exact (MeasurementDimension.pullback F₀ (fun x => record (u₀.datum M ℓ x))
    (g r) [] m).symm.trans (he r hr)

end Prior
end Weighed
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
